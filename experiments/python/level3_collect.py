"""Collect the odd parts of all even n <= 2T with level(n) = ||n||_2 - M(n) = 3.

Usage: python experiments/python/level3_collect.py DIR [LEVEL=3]
  DIR must contain T1e9.bin (from `build/lcomplexity 2 1000000000 DIR/T1e9.bin`);
  writes DIR/lev3_odd.pkl.  Chunks of 10^7 entries keep memory well under 1 GB.
Exactness: M(2t) = ceil(log2 t) = bit_length(t - 1); bit lengths come from np.frexp,
which is exact for integers < 2^53.
"""
import pickle
import sys

import numpy as np

D = sys.argv[1]
LEV = int(sys.argv[2]) if len(sys.argv) > 2 else 3
f = np.memmap(D + "/T1e9.bin", dtype=np.uint8, mode="r")
CH = 10 ** 7
odd = set()
for s0 in range(0, f.size, CH):
    c = np.asarray(f[s0:s0 + CH]).astype(np.int16)
    t = np.arange(s0 + 1, s0 + 1 + c.size, dtype=np.int64)
    bl = np.frexp((t - 1).astype(np.float64))[1].astype(np.int16)  # bit_length(t-1); 0 for t=1
    for v in t[(c - bl) == LEV]:
        o = int(v)
        while o % 2 == 0:
            o //= 2
        odd.add(o)
pickle.dump(sorted(odd), open(D + (f"/lev{LEV}_odd.pkl"), "wb"))
print(f"distinct odd parts at level {LEV}:", len(odd))
