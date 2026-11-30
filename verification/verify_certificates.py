"""Verify the AX-IC-0005 counterexample certificates, independently of all other code.

Each certificate is an expression over {2, +, *, (, )}.  This script parses and
evaluates it with Python integers (no imports from this repository) and counts
the 2's.  A valid expression for n with k twos proves ||n||_2 <= k.

Claims checked:
  6^16  = 2^15 * (2 * 3^16)  : ||6^16||_2  <= 47   (Zhang Conj. 2 predicts 48)
  10^10 = 2^6  * (2^4 * 5^10): ||10^10||_2 <= 39   (Zhang Conj. 2 predicts 40)
and since ||2z||_2 <= ||z||_2 + 1, for every m >= 0:
  ||2^m 6^16||_2 <= m + 47  and  ||2^m 10^10||_2 <= m + 39.
"""

import json
import re
from pathlib import Path

CERT = Path(__file__).resolve().parents[1] / "results" / "AX-IC-0005-certificates.json"


def evaluate(expr):
    pos = 0

    def E():
        nonlocal pos
        v, c = T()
        while pos < len(expr) and expr[pos] == "+":
            pos += 1
            v2, c2 = T()
            v, c = v + v2, c + c2
        return v, c

    def T():
        nonlocal pos
        v, c = F()
        while pos < len(expr) and expr[pos] == "*":
            pos += 1
            v2, c2 = F()
            v, c = v * v2, c + c2
        return v, c

    def F():
        nonlocal pos
        if expr[pos] == "2":
            pos += 1
            return 2, 1
        if expr[pos] != "(":
            raise ValueError(f"bad char at {pos}")
        pos += 1
        v, c = E()
        if expr[pos] != ")":
            raise ValueError(f"expected ) at {pos}")
        pos += 1
        return v, c

    v, c = E()
    if pos != len(expr):
        raise ValueError("trailing input")
    return v, c


def _parse_value(s):
    """Parse a product of terms 'a' or 'a**b' (non-negative integers), e.g. '2**4*5**10'."""
    if not re.fullmatch(r"\d+(\*\*\d+)?(\*\d+(\*\*\d+)?)*", s):
        raise ValueError(f"bad value literal {s!r}")
    total = 1
    for base, exp in re.findall(r"(\d+)(?:\*\*(\d+))?", s):
        total *= int(base) ** (int(exp) if exp else 1)
    return total


def main():
    certs = json.loads(CERT.read_text())
    ok = True
    for name, d in certs.items():
        v, c = evaluate(d["expr"])
        target = _parse_value(d["value"])
        good = v == target and c == d["twos"]
        ok &= good
        print(f"{name}: value {'OK' if v == target else 'MISMATCH'} ({d['value']}), "
              f"twos = {c} (claimed {d['twos']}), conjectured {d['conjectured']}: "
              f"{'PASS' if good and c < d['conjectured'] else 'FAIL'}")
        ok &= c < d["conjectured"]
    print("ALL CERTIFICATES VALID" if ok else "CERTIFICATE FAILURE")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
