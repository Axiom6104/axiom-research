"""Explore the 'level' of even n in 2-complexity.

level(n) = ||n||_2 - M(n),  M(n) = ceil(log2 n) - 1  (so 2^M < n <= 2^(M+1)).
Zhang Thm 1 classifies level 1 and level 2.  Here we list the odd parts o of
even n <= 2T with level(n) <= L, the shifts s (n = 2^s o) at which they occur,
and the binary weight of o.

Usage: python experiments/python/level_explore.py build/lcomplexity T L
"""

import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

import numpy as np


def main():
    binary, T, L = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "f.bin"
        subprocess.run([binary, "2", str(T), str(out)], check=True,
                       stdout=subprocess.DEVNULL)
        f = np.fromfile(out, dtype=np.uint8)
    # n = 2t, t = 1..T ; M(n) = bitlen(n-1) - 1
    by_odd = defaultdict(dict)
    CH = 10_000_000
    for s0 in range(0, T, CH):
        t = np.arange(s0 + 1, s0 + 1 + min(CH, T - s0), dtype=np.int64)
        n = 2 * t
        M = np.floor(np.log2(n - 1)).astype(np.int64)  # bitlen(n-1)-1 for n>=2
        # exact fix-up of float log2 at powers of two
        M = np.where((np.int64(1) << (M + 1)) < n, M + 1, M)
        M = np.where((np.int64(1) << M) >= n, M - 1, M)
        lev = f[s0:s0 + t.size].astype(np.int64) - M
        for idx in np.flatnonzero(lev <= L).tolist():
            nn = int(n[idx])
            s = (nn & -nn).bit_length() - 1
            o = nn >> s
            by_odd[o][s] = int(lev[idx])
    print(f"even n <= {2*T} with level <= {L}: {sum(len(v) for v in by_odd.values())}; distinct odd parts: {len(by_odd)}")
    hist = defaultdict(int)
    for o in by_odd:
        hist[bin(o).count('1')] += 1
    print("binary weight of odd part -> count:", dict(sorted(hist.items())))
    # odd parts of weight >= 5, with level per shift
    big = sorted((o for o in by_odd if bin(o).count('1') >= 5), key=lambda o: (bin(o).count('1'), o))
    for o in big[:60]:
        print(f"o={o} bin={bin(o)[2:]} w={bin(o).count('1')} levels(s:level)={dict(sorted(by_odd[o].items()))}")
    for name, o in (("10^5", 3125), ("6^8", 3 ** 8), ("6^9", 3 ** 9)):
        print(name, "odd part", o, "present at level <=", L, ":", o in by_odd)


if __name__ == "__main__":
    main()
