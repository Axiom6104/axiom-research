"""Check the computed complexity table against Altman-Zelinsky Theorem 1.6.

Altman & Zelinsky, "Numbers with integer complexity close to the lower bound",
INTEGERS 12 (2012), arXiv:1207.4841, Theorem 1.6 (as read from the ar5iv HTML
rendering on 2026-11-30): n with defect delta(n) = C(n) - 3 log_3 n < 1 are
exactly the following, with the stated complexities:
    3^k (k>=1)                  3k
    2^a 3^k, a <= 9, a+k >= 1   2a + 3k
    5 * 2^a 3^k, a <= 3         5 + 2a + 3k
    7 * 2^a 3^k, a <= 2         6 + 2a + 3k
    19 * 3^k                    9 + 3k
    13 * 3^k                    8 + 3k
    (3^m + 1) 3^k, m >= 1       1 + 3m + 3k
(n = 1 has defect exactly 1.)

delta(n) < 1  <=>  C(n) - 1 < 3 log_3 n  <=>  3^(C(n)-1) < n^3   (exact test).
A float pre-filter with margin 0.01 selects candidates; every decision is then
made with exact integers.  Checks both directions on n <= N:
  (i)  every n with delta(n) < 1 is in a listed family with the listed C(n);
  (ii) every family member n <= N has delta(n) < 1 and the listed C(n).

Usage: python verification/verify_defect_below_one.py build/complexity N
"""

import math
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np


def families(N):
    fam = {}

    def add(n, c):
        if n <= N:
            assert n not in fam or fam[n] == c, (n, fam.get(n), c)
            fam[n] = c

    p3 = [3 ** k for k in range(0, 40) if 3 ** k <= N]
    for k, t in enumerate(p3):
        for a in range(0, 10):
            if a + k >= 1:
                add(2 ** a * t, 2 * a + 3 * k)
        for a in range(0, 4):
            add(5 * 2 ** a * t, 5 + 2 * a + 3 * k)
        for a in range(0, 3):
            add(7 * 2 ** a * t, 6 + 2 * a + 3 * k)
        add(19 * t, 9 + 3 * k)
        add(13 * t, 8 + 3 * k)
        for m in range(1, 40):
            if (3 ** m + 1) * t > N:
                break
            add((3 ** m + 1) * t, 1 + 3 * m + 3 * k)
    return fam


def main():
    binary, N = sys.argv[1], int(sys.argv[2])
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "c.bin"
        subprocess.run([binary, str(N), str(out)], check=True,
                       stdout=subprocess.DEVNULL)
        c = np.fromfile(out, dtype=np.uint8)
    low = set()
    CH = 10_000_000  # chunked to keep memory well under the 2 GB budget
    for s in range(0, N, CH):
        cc = c[s:s + CH].astype(np.float64)
        n = np.arange(s + 1, s + 1 + cc.size, dtype=np.float64)
        approx = cc - 3.0 * np.log(n) / math.log(3.0)
        for m in (np.flatnonzero(approx < 1.01) + s + 1).tolist():
            if m >= 2 and 3 ** (int(c[m - 1]) - 1) < m ** 3:
                low.add(m)
    fam = families(N)
    fails = 0
    for m in sorted(low):
        if m not in fam:
            fails += 1
            print(f"(i) FAIL: delta({m}) < 1 but not in a listed family")
        elif fam[m] != int(c[m - 1]):
            fails += 1
            print(f"(i) FAIL: C({m}) = {int(c[m-1])}, family says {fam[m]}")
    for m, cm in fam.items():
        if int(c[m - 1]) != cm or not (3 ** (cm - 1) < m ** 3):
            fails += 1
            print(f"(ii) FAIL: family member {m}: C={int(c[m-1])}, listed {cm}")
    print(f"N={N}: numbers with delta<1 (n>=2): {len(low)}; family members <= N: {len(fam)}")
    print("ALL OK" if fails == 0 else f"FAILURES: {fails}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
