"""Numerically check the Lean hypotheses ZhangCor2 / ZhangCor4 (exactly as formalized in
proofs/lean/AxiomIC/Two/Induction.lean) on an exact 2-complexity table.

  ZhangCor2: 2 | n, n > 0, wt n >= 3  ->  2n <= 2^C2(n)   <=>  C2(n) >= bitlen(n-1) + 1
  ZhangCor4: 2 | n, n > 0, wt n >= 5  ->  4n <= 2^C2(n)   <=>  C2(n) >= bitlen(n-1) + 2
(2^a n <= 2^C  <=>  n <= 2^(C-a)  <=>  C - a >= ceil(log2 n) = bitlen(n-1), exact for n >= 1.)
A violation would make AX-IC-0004's Lean theorem vacuous; none is a proof of the hypotheses.

Usage: python verification/check_zhang_hypotheses.py TABLE.bin   (raw bytes, byte t-1 = ||2t||_2)
"""
import sys
import numpy as np

f = np.memmap(sys.argv[1], dtype=np.uint8, mode="r")
T = f.size
pows = np.array([1 << k for k in range(63)], dtype=np.int64)
bad2 = bad4 = n2 = n4 = 0
CH = 10_000_000  # keeps peak memory well under the 2 GB budget
for s in range(0, T, CH):
    t = np.arange(s + 1, s + 1 + min(CH, T - s), dtype=np.int64)
    n = 2 * t
    c = f[s:s + t.size].astype(np.int64)
    bl = np.searchsorted(pows, n - 1, side="right")  # bitlen(n-1)
    w = np.bitwise_count(n)
    m2, m4 = w >= 3, w >= 5
    n2 += int(m2.sum()); n4 += int(m4.sum())
    bad2 += int((m2 & (c < bl + 1)).sum()); bad4 += int((m4 & (c < bl + 2)).sum())
print(f"even n <= {2*T}: ZhangCor2 instances {n2}, violations {bad2}; ZhangCor4 instances {n4}, violations {bad4}")
sys.exit(1 if bad2 or bad4 else 0)
