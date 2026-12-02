"""Bounded closure check for AX-IC-0010 (the level <= 3 shape classification).

Shapes: the level-1, -2, -3 skeletons found from the exact table (P = 2^e, e >= 1).
For an expression with k twos and value v, its level is k - M(v), M(v) = ceil(log2 v) - 1;
this is invariant under multiplying by powers of 2, so we index by odd parts.

LOOKUP: lev_S(o) = least level of a shape instance (exponents <= E2) with odd part o.
CHECK : for operands a, b (shape instances, exponents <= E1, level <= 3):
  * products a*b with la + lb <= 4 and level(ab) := ka + kb - M(ab) <= 3, and
  * sums 2^j a + y (0 <= j <= E1, y in {2,...,14}, costs ||y||_2) with level <= 3,
  the result's odd part o must satisfy lev_S(o) <= that level.
A failure means either a gap in the shape list or an instance outside the lookup range
(reported separately).  This is a bounded consistency check, NOT a proof.

Usage: python experiments/python/level3_closure.py [E1=6] [E2=13]
"""
import itertools
import re
import sys

E1 = int(sys.argv[1]) if len(sys.argv) > 1 else 6
E2 = int(sys.argv[2]) if len(sys.argv) > 2 else 13
SHAPES = ["P", "2+P",
          "2+P*(2+P)", "(2+P)*(2+P)", "(2+P)*(2+P*(2+P))", "(2+P)*(2+P)*(2+P)",
          "2+P*(2+P*(2+P))", "(2+P)*(2+P*(2+P))", "2+P*(2+P)*(2+P)",
          "(2+P)*(2+P*(2+P)*(2+P))", "(2+P)*(2+P)*(2+P*(2+P))", "(2+P)*(2+P*(2+P*(2+P)))",
          "2+P*(2+P)*(2+P*(2+P))", "(2+P*(2+P))*(2+P*(2+P))", "(2+P)*(2+P)+2",
          "((2+P)*(2+P)+2)*(2+P)", "(2+P)*(2+P*(2+P))+2", "2+P*(2+P)*(2+P)*(2+P)",
          "(2+P)*(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)+2"]
M = lambda v: (v - 1).bit_length() - 1  # noqa: E731
COST_Y = {2: 1, 4: 2, 6: 3, 8: 3, 10: 4, 12: 4, 14: 5}


def odd(v):
    return v >> ((v & -v).bit_length() - 1)


def instances(E):
    for sh in SHAPES:
        npar = sh.count("P")
        lit = len(re.findall(r"2", sh))
        tmpl = sh
        for i in range(npar):
            tmpl = tmpl.replace("P", f"(2**e[{i}])", 1)
        code = compile(tmpl, "<shape>", "eval")
        for e in itertools.product(range(1, E + 1), repeat=npar):
            v = eval(code)
            k = lit + sum(e)
            lv = k - M(v)
            if lv <= 3:
                yield v, k, lv


lev_S = {}
for v, k, lv in instances(E2):
    o = odd(v)
    if lv < lev_S.get(o, 99):
        lev_S[o] = lv
ops = list({(v, k, lv) for v, k, lv in instances(E1)})
print(f"lookup odd parts (E2={E2}): {len(lev_S)}; operands (E1={E1}): {len(ops)}")

fails = []
checked = 0
by_lev = {L: [x for x in ops if x[2] == L] for L in (1, 2, 3)}
for (La, Lb) in ((1, 1), (1, 2), (1, 3), (2, 2)):
    for (a, ka, la) in by_lev[La]:
        for (b, kb, lb) in by_lev[Lb]:
            p = a * b
            lv = ka + kb - M(p)
            if lv <= 3:
                checked += 1
                if lev_S.get(odd(p), 99) > lv:
                    fails.append(("mul", a, b, lv))
for (a, ka, la) in ops:
    for j in range(E1 + 1):
        A = a << j
        for y, ky in COST_Y.items():
            s = A + y
            lv = ka + j + ky - M(s)
            if lv <= 3:
                checked += 1
                if lev_S.get(odd(s), 99) > lv:
                    fails.append(("add", A, y, lv))
print(f"combinations with level <= 3 checked: {checked}; failures: {len(fails)}")
for f in fails[:15]:
    print("  ", f, "odd part", odd(f[1] * f[2] if f[0] == "mul" else f[1] + f[2]))
