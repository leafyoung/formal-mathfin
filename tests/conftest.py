"""Shared by every test module."""
from __future__ import annotations

import pytest


def pytest_addoption(parser):
    parser.addoption("--strict-skips", action="store_true",
                     help="Fail on skipped tests or modules; require all fixtures with -m compiled")


def pytest_configure(config):
    config.addinivalue_line("markers", "compiled: requires the built Lean tools and lake env")
    if config.getoption("--strict-skips"):
        config.pluginmanager.register(_StrictSkips())


class _StrictSkips:
    def __init__(self):
        self.skipped = []

    def pytest_collection_finish(self, session):
        if session.config.getoption("markexpr").strip() == "compiled":
            required = {"test_downstream_compiled.py", "test_proof_integrity.py",
                        "test_public_api.py", "test_ledger.py"}
            selected = {item.path.name for item in session.items if item.get_closest_marker("compiled")}
            if missing := required - selected:
                raise pytest.UsageError("Missing compiled fixtures in: " + ", ".join(sorted(missing)))

    def pytest_runtest_logreport(self, report):
        if report.skipped and not hasattr(report, "wasxfail"):
            self.skipped.append(report.nodeid)

    pytest_collectreport = pytest_runtest_logreport  # includes module-level importorskip

    def pytest_sessionfinish(self, session, exitstatus):
        if self.skipped and exitstatus == pytest.ExitCode.OK:
            session.exitstatus = pytest.ExitCode.TESTS_FAILED

    def pytest_terminal_summary(self, terminalreporter):
        if self.skipped:
            terminalreporter.write_sep("=", "Unexpected skips (--strict-skips)")
            for nodeid in self.skipped:
                terminalreporter.write_line(nodeid)


@pytest.fixture(scope="session")
def benchmark_entries():
    """Read-only snapshot shared by the repository's corpus gates."""
    from tools.verify.corpus import iter_entries

    return tuple(iter_entries())


@pytest.fixture(autouse=True)
def own_lean_slot(tmp_path_factory, monkeypatch):
    """A test never queues for the machine's real Lean slot, nor holds it from other work."""
    monkeypatch.setenv("LEAN_CHECK_LOCK", str(tmp_path_factory.mktemp("slot") / "lean.lock"))
