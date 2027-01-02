"""Check the CI selection policy in isolated, tiny pytest sessions."""

import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest


@pytest.fixture
def run_pytest(tmp_path):
    shutil.copyfile(Path(__file__).with_name("conftest.py"), tmp_path / "conftest.py")
    (tmp_path / "test_present.py").write_text("import pytest\n@pytest.mark.compiled\ndef test_present(): pass\n")

    def run(*args):
        return subprocess.run([sys.executable, "-m", "pytest", "-q", *args], cwd=tmp_path,
                              env=dict(os.environ, PYTEST_ADDOPTS="", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1"),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    return run


def test_strict_skips_includes_collection_and_runtime_but_not_deselection(tmp_path, run_pytest):
    (tmp_path / "test_module.py").write_text('import pytest\npytest.skip("missing package", allow_module_level=True)\n')
    (tmp_path / "test_cases.py").write_text('import pytest\ndef test_ok(): pass\ndef test_gap(): pytest.skip("missing tool")\n')
    assert run_pytest().returncode == 0
    strict = run_pytest("--strict-skips", "-m", "not compiled")
    assert strict.returncode == pytest.ExitCode.TESTS_FAILED, strict.stdout
    assert "test_module.py" in strict.stdout and "test_cases.py::test_gap" in strict.stdout
    selected = run_pytest("--strict-skips", "test_cases.py", "-k", "test_ok")
    assert selected.returncode == 0, selected.stdout


def test_strict_compiled_lane_needs_the_required_fixtures(run_pytest):
    strict = run_pytest("--strict-skips", "-m", "compiled")
    assert strict.returncode != 0 and "Missing compiled fixtures" in strict.stdout, strict.stdout
