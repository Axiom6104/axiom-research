"""Convert a {2,+,*,()} expression string into a Lean `AxiomIC.Expr` term
(`.one` is the leaf 2, `.add`, `.mul`).  Untrusted helper: Lean re-checks value and count.

Usage: python scripts/cert_to_lean.py "<expr>"
"""
import sys

sys.setrecursionlimit(100000)


def to_lean(s):
    pos = 0

    def E():
        nonlocal pos
        t = T()
        while pos < len(s) and s[pos] == "+":
            pos += 1
            t = f"(.add {t} {T()})"
        return t

    def T():
        nonlocal pos
        f = F()
        while pos < len(s) and s[pos] == "*":
            pos += 1
            f = f"(.mul {f} {F()})"
        return f

    def F():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            v = E()
            assert s[pos] == ")"
            pos += 1
            return v
        assert s[pos] == "2", s[pos:pos + 10]
        pos += 1
        return ".one"

    out = E()
    assert pos == len(s)
    return out


if __name__ == "__main__":
    print(to_lean(sys.argv[1].replace(" ", "")))
