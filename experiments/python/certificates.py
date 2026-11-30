"""Extract explicit 2-complexity expressions (upper-bound certificates).

Given the exact table f (f[t] = ||2t||_2), reconstruct an optimal expression for
a target even n by finding a split that attains f.  The resulting expression is
then checked *independently of the table*: it is a string over {2,+,*,(,)}
which is evaluated by a tiny parser with Python integers, and its 2's are
counted.  A valid expression is a rigorous upper bound ||n||_2 <= #2's.

Usage: python experiments/python/certificates.py build/lcomplexity T n1 n2 ...
"""

import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np


def reconstruct(f, n):
    """Return an expression string of minimal length for even n (n/2 <= len(f))."""
    t = n // 2
    k = int(f[t - 1])
    if t == 1:
        return "2"
    # product: n = (2a)(2b)  <=>  t = 2ab
    if t % 2 == 0:
        s = t // 2
        a = 1
        while a * a <= s:
            if s % a == 0 and int(f[a - 1]) + int(f[s // a - 1]) == k:
                return f"({reconstruct(f, 2 * a)})*({reconstruct(f, 2 * (s // a))})"
            a += 1
    # sum: n = 2a + 2(t-a); search a in increasing chunks (bounded memory)
    CH = 1 << 20
    lo = 1
    while lo <= t // 2:
        hi = min(t // 2, lo + CH - 1)
        a = np.arange(lo, hi + 1)
        ok = np.flatnonzero(f[a - 1].astype(np.int32) + f[t - a - 1].astype(np.int32) == k)
        if ok.size:
            a0 = int(a[ok[0]])
            return f"{reconstruct(f, 2 * a0)}+{reconstruct(f, 2 * (t - a0))}"
        lo = hi + 1
    raise AssertionError(f"no split found for n={n}")


def evaluate(expr):
    """Independent evaluator: returns (value, number of 2's). Grammar:
    E := T ('+' T)* ; T := F ('*' F)* ; F := '2' | '(' E ')'."""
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
        assert expr[pos] == "(", expr[pos:]
        pos += 1
        v, c = E()
        assert expr[pos] == ")"
        pos += 1
        return v, c

    v, c = E()
    assert pos == len(expr)
    return v, c


def main():
    binary, T = sys.argv[1], int(sys.argv[2])
    targets = [int(x) for x in sys.argv[3:]]
    sys.setrecursionlimit(10000)
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "f.bin"
        subprocess.run([binary, "2", str(T), str(out)], check=True, stdout=subprocess.DEVNULL)
        f = np.fromfile(out, dtype=np.uint8)
    for n in targets:
        e = reconstruct(f, n)
        v, c = evaluate(e)
        assert v == n, (v, n)
        print(f"n={n}  ||n||_2 <= {c}  (table: {int(f[n//2-1])})\n  expr: {e}")


if __name__ == "__main__":
    main()
