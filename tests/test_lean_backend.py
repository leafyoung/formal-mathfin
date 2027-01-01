"""Unit tests for the daemon's Lean elaboration wrapper (`LeanBackend.run_raw`).

These use a FAKE lean-interact server — no Lean process is booted — so they run
on the host with zero memory cost (the memory doctrine is about live Lean envs).
`run_raw` imports `Command` from lean_interact, so the module must be importable;
skip cleanly if it is not (e.g. a CI pytest job without the extra installed).
"""

import json
from types import SimpleNamespace

import pytest

pytest.importorskip("lean_interact")  # run_raw does `from lean_interact import Command`

from tools.verify import cli, lean_backend
from tools.verify.lean_backend import LeanBackend, _ELAB_TIMEOUT_S


class _FakeServer:
    """Records the kwargs each `.run` call receives; behaviour is injected."""

    def __init__(self, behavior):
        self._behavior = behavior
        self.calls: list[dict] = []
        self.closed = False

    def close(self):
        self.closed = True

    def run(self, request, *, timeout=None, **kw):
        self.calls.append({"timeout": timeout})
        return self._behavior(request, timeout)


def _backend_with(server) -> LeanBackend:
    b = LeanBackend()
    b._server = server
    return b


def test_run_raw_bounds_each_elaboration_with_a_finite_timeout():
    # the root cause of the daemon wedging forever: run() was called with no
    # timeout (lean-interact's DEFAULT_TIMEOUT is None → the socket read blocks
    # indefinitely on a spinning tactic). run_raw MUST pass a finite timeout.
    srv = _FakeServer(lambda req, timeout: "RESPONSE")
    out = _backend_with(srv).run_raw("import Mathlib\n#check 1")
    assert out == "RESPONSE"
    assert srv.calls[0]["timeout"] == _ELAB_TIMEOUT_S
    assert _ELAB_TIMEOUT_S is not None and _ELAB_TIMEOUT_S > 0


def test_run_raw_timeout_surfaces_cleanly_and_does_not_retry():
    # a spinning elaboration: lean-interact kills the REPL and raises TimeoutError.
    # run_raw must NOT retry (re-running the same code just spins again) and must
    # surface a clear failure the daemon can return to the client.
    def spin(req, timeout):
        raise TimeoutError(
            f"The Lean server did not respond in time (timeout={timeout}) and is now killed.")

    srv = _FakeServer(spin)
    with pytest.raises(TimeoutError, match="timed out"):
        _backend_with(srv).run_raw("theorem x : False := by nlinarith")
    assert len(srv.calls) == 1  # exactly one attempt — no retry-spin


@pytest.mark.parametrize("args, budget", [([], 3.5), (["--timeout", "2"], 2)])
def test_cli_deadline_reaches_the_repl_and_timeout_is_not_a_proof(tmp_path, monkeypatch, capsys, args, budget):
    def spin(req, timeout):
        raise TimeoutError("no reply")

    server = _FakeServer(spin)
    monkeypatch.setattr(lean_backend, "_ELAB_TIMEOUT_S", 10)
    monkeypatch.setattr(LeanBackend, "is_available", lambda self: True)
    monkeypatch.setattr(cli, "LeanBackend", lambda local_project: _backend_with(server))
    config = tmp_path / "check.toml"
    config.write_text("[mathfinlib.lean]\ndefault_timeout = 3.5\n")
    path = tmp_path / "bench.json"
    path.write_text(json.dumps([{"id": "t", "name": "spin", "domain": "martingales",
                                 "code": {"lean": "theorem t : False := by nlinarith"}}]))
    assert cli.main([str(path), "--config", str(config), *args]) == 1
    out = capsys.readouterr().out
    assert "[TIME] lean: timeout" in out and "0 verified, 0 partial, 1 failed" in out
    assert server.calls == [{"timeout": budget}] and server.closed


@pytest.mark.parametrize("recovery_seconds", [3, 5])
def test_repl_recovery_spends_the_original_deadline(monkeypatch, recovery_seconds):
    now = 0

    def die(req, timeout):
        raise BrokenPipeError("server closed")

    first = _FakeServer(die)
    second = _FakeServer(lambda req, timeout: "response")
    backend = _backend_with(first)

    def restart():
        nonlocal now
        now += recovery_seconds
        backend._server = second

    monkeypatch.setattr(backend, "_restart_server", restart)
    monkeypatch.setattr(lean_backend, "time", SimpleNamespace(monotonic=lambda: now))
    monkeypatch.setattr(lean_backend, "_ELAB_TIMEOUT_S", 4)
    if recovery_seconds == 5:
        with pytest.raises(TimeoutError):
            backend.run_raw("#check True", timeout=5)
        assert not second.calls
    else:
        assert backend.run_raw("#check True", timeout=5) == "response"
        assert second.calls == [{"timeout": 2}]
    assert first.calls == [{"timeout": 4}]


def test_a_late_response_cannot_be_verified(monkeypatch):
    now = 0

    def late(req, timeout):
        nonlocal now
        now += 2
        return "response"

    monkeypatch.setattr(lean_backend, "time", SimpleNamespace(monotonic=lambda: now))
    with pytest.raises(TimeoutError):
        _backend_with(_FakeServer(late)).run_raw("#check True", timeout=1)
