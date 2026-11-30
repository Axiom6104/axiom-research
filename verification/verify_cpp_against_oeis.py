"""Verify the C++ engine's table for n <= N against external OEIS data.

Checks:
  * every A005520 entry (smallest n with C(n) = k) with value <= N;
  * every A005245 b-file entry (n <= 10000);
  * A000792 as E(k) = largest n with C(n) <= k: C(E(k)) = k, and no n in
    (E(k), N] has C(n) <= k, for every k with E(k) < N.

Usage: python verification/verify_cpp_against_oeis.py build/complexity N
Exit status non-zero on any failure.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
EXT = ROOT / "data" / "external"


def bfile(name):
    d = {}
    for line in (EXT / name).read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            k, v = line.split()
            d[int(k)] = int(v)
    return d


def main():
    binary, N = sys.argv[1], int(sys.argv[2])
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "c.bin"
        subprocess.run([binary, str(N), str(out)], check=True)
        c = np.fromfile(out, dtype=np.uint8)  # c[n-1] = C(n)
    fails = 0

    a5520 = bfile("b005520.txt")
    checked = 0
    for k, n in sorted(a5520.items()):
        if n > N:
            continue
        idx = np.flatnonzero(c == k)
        got = int(idx[0]) + 1 if idx.size else None
        checked += 1
        if got != n:
            fails += 1
            print(f"A005520 FAIL k={k} expected {n} got {got}")
    print(f"A005520: checked {checked} entries <= {N}")

    a5245 = bfile("b005245.txt")
    bad = [n for n, v in a5245.items() if n <= N and c[n - 1] != v]
    fails += len(bad)
    print(f"A005245: checked {sum(1 for n in a5245 if n <= N)} entries, mismatches {bad[:10]}")

    a792 = bfile("b000792.txt")
    cnt = 0
    for k, e in a792.items():
        if k >= 1 and e + 1 <= N:
            cnt += 1
            if c[e - 1] != k and not (k == 1 and e == 1):
                fails += 1
                print(f"A000792 FAIL: C({e}) = {c[e-1]} != {k}")
            # E(k) is the largest n with C(n) <= k:
            if c[e:].size and int(c[e:].min()) <= k and e < N:
                # some n > E(k) within range has complexity <= k
                fails += 1
                print(f"A000792 FAIL: some n in ({e}, {N}] has C(n) <= {k}")
    print(f"A000792: checked {cnt} entries")
    print("ALL OK" if fails == 0 else f"FAILURES: {fails}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
