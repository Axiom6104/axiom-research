import sys
from fractions import Fraction
import numpy as np
S = sys.argv[1]  # directory holding T1e9.bin (build/lcomplexity 2 1000000000)
f = np.memmap(S + "/T1e9.bin", dtype=np.uint8, mode="r"); T = f.size
CH = 10 ** 7
best = {}  # level -> (max gap fraction (2^(M+1) - n)/2^M minimal, n)
for s0 in range(0, T, CH):
    c = np.asarray(f[s0:s0 + CH]).astype(np.int64)
    t = np.arange(s0 + 1, s0 + 1 + c.size, dtype=np.int64)
    bl = np.frexp((t - 1).astype(np.float64))[1].astype(np.int64)  # = M(2t) = ceil(log2 t)
    lev = c - bl
    ispow = (t & (t - 1)) == 0
    # gap g = (2^(M+1) - n) / 2^M with n = 2t, 2^(M+1) = 2^(bl+1): g = (2^(bl+1) - 2t)/2^bl
    for L in range(1, 6):
        sel = (lev == L) & ~ispow
        if not sel.any(): continue
        tt = t[sel]; bb = bl[sel]
        g = (np.ldexp(1.0, (bb + 1).astype(np.int32)) - 2.0 * tt) / np.ldexp(1.0, bb.astype(np.int32))
        i = int(np.argmin(g))
        cand = (float(g[i]), int(2 * tt[i]))
        if L not in best or cand[0] < best[L][0]: best[L] = cand
for L in sorted(best):
    g, n = best[L]
    M = (n - 1).bit_length() - 1
    print(f"level {L}: max mantissa (non-powers of 2) = 2 - {Fraction(2**(M+1) - n, 2**M)}  at n = {n} = {bin(n)}")
