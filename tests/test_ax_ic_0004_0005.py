"""Regression tests for AX-IC-0004 (case check) and AX-IC-0005 (certificates)."""

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))

from check_ax_ic_0004 import check  # noqa: E402
from verify_certificates import evaluate, _parse_value  # noqa: E402


def test_case_check_ranges():
    assert check(3, 12) == (2, 9)
    assert check(5, 8) == (3, 5)


def test_certificates_valid():
    certs = json.loads((ROOT / "results" / "AX-IC-0005-certificates.json").read_text())
    for d in certs.values():
        v, c = evaluate(d["expr"])
        assert v == _parse_value(d["value"])
        assert c == d["twos"] < d["conjectured"]


def test_certificate_script_exit_code():
    r = subprocess.run([sys.executable, "-I", str(ROOT / "verification" / "verify_certificates.py")])
    assert r.returncode == 0


def test_evaluator_rejects_garbage():
    import pytest
    for bad in ["3", "2+", "(2", "2)", "2**2", ""]:
        with pytest.raises(Exception):
            evaluate(bad)
