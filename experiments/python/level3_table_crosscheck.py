"""Independent cross-check of the level <= 3 classification against the exact table.

Generate every scaled instance 2^j * S(e) <= 2*10^9 of the 19 shapes with instance level
(cost - M) <= 3, record the minimum level per value, and compare with the exact table:
for every even n <= 2*10^9:  table_level(n) <= 3  <=>  n has such an instance, and then
table_level(n) == min instance level.

Usage: python experiments/python/level3_table_crosscheck.py DIR   (DIR holds T1e9.bin)
"""
import itertools
import re
import sys

import numpy as np

D = sys.argv[1]
f = np.memmap(D + "/T1e9.bin", dtype=np.uint8, mode="r")
N = 2 * f.size
SH = ["P", "2+P", "2+P*(2+P)", "(2+P)*(2+P)",
      "(2+P)*(2+P*(2+P)*(2+P))", "(2+P)*(2+P)*(2+P*(2+P))", "(2+P)*(2+P*(2+P*(2+P)))",
      "2+P*(2+P)*(2+P*(2+P))", "(2+P*(2+P))*(2+P*(2+P))", "((2+P)*(2+P)+2)*(2+P)",
      "(2+P)*(2+P*(2+P))+2", "2+P*(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)*(2+P)",
      "(2+P)*(2+P)*(2+P)+2", "2+P*(2+P*(2+P))", "(2+P)*(2+P*(2+P))", "2+P*(2+P)*(2+P)",
      "(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)+2"]
M = lambda v: (v - 1).bit_length() - 1  # noqa: E731
best = {}
for sh in SH:
    p = sh.count("P")
    it = iter(range(p))
    code = compile(re.sub("P", lambda m: f"(2**e[{next(it)}])", sh), "<s>", "eval")
    lit = len(re.findall(r"2", sh))

    def rec(prefix):
        # enumerate exponents with early cutoff: values grow with each exponent
        i = len(prefix)
        if i == p:
            e = prefix
            v = eval(code)
            k = lit + sum(e)
            lv = k - M(v)
            if lv <= 3:
                while v <= N:
                    if lv < best.get(v, 99):
                        best[v] = lv
                    v *= 2                       # scaling keeps the level
            return
        for x in range(1, 32):
            e = prefix + (x,) + (1,) * (p - i - 1)
            if eval(code) > N:
                break
            rec(prefix + (x,))
    rec(())
print("values <= 2e9 with an instance of level <= 3:", len(best))
mism = 0
for n, lv in best.items():
    t = int(f[n // 2 - 1]) - M(n)
    if t != lv:
        mism += 1
        if mism <= 5:
            print("  level mismatch", n, "table", t, "instances", lv)
# converse: every table entry with level <= 3 must be in `best`
CH = 10 ** 7
missing = 0
for s0 in range(0, f.size, CH):
    c = np.asarray(f[s0:s0 + CH]).astype(np.int16)
    t = np.arange(s0 + 1, s0 + 1 + c.size, dtype=np.int64)
    bl = np.frexp((t - 1).astype(np.float64))[1].astype(np.int16)
    for tt in t[(c - bl) <= 3]:
        if int(2 * tt) not in best:
            missing += 1
            if missing <= 5:
                print("  table level<=3 but no instance:", int(2 * tt))
print(f"level mismatches: {mism}; table numbers of level <= 3 without an instance: {missing}")
