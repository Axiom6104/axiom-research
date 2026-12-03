"""Bounded redundancy check for level-4 shapes: a shape is (boundedly) redundant if each of its
instances with level <= 4 (exponents <= E_p) is a scaled instance (value <=, same odd part)
of another listed shape at level <= its own.  Heuristic pruning aid, not a proof.

Usage: python experiments/python/level4_prune.py SHAPES_FILE
"""
import itertools
import re
import sys
from collections import defaultdict

lines = open(sys.argv[1]).read().splitlines()
L4 = [l.split()[-1] for l in lines if l.startswith("  n=")]
LOW = ["P", "2+P", "2+P*(2+P)", "(2+P)*(2+P)",
       "(2+P)*(2+P*(2+P)*(2+P))", "(2+P)*(2+P)*(2+P*(2+P))", "(2+P)*(2+P*(2+P*(2+P)))",
       "2+P*(2+P)*(2+P*(2+P))", "(2+P*(2+P))*(2+P*(2+P))", "((2+P)*(2+P)+2)*(2+P)",
       "(2+P)*(2+P*(2+P))+2", "2+P*(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)*(2+P)",
       "(2+P)*(2+P)*(2+P)+2", "2+P*(2+P*(2+P))", "(2+P)*(2+P*(2+P))", "2+P*(2+P)*(2+P)",
       "(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)+2"]
ALL = list(dict.fromkeys(LOW + L4))
M = lambda v: (v - 1).bit_length() - 1  # noqa: E731
odd = lambda v: v >> ((v & -v).bit_length() - 1)  # noqa: E731
EP = {1: 14, 2: 14, 3: 14, 4: 11, 5: 8, 6: 6}


def inst(sh):
    p = sh.count("P")
    it = iter(range(p))
    code = compile(re.sub("P", lambda m: f"(2**e[{next(it)}])", sh), "<s>", "eval")
    lit = len(re.findall(r"2", sh))
    for e in itertools.product(range(1, EP[p] + 1), repeat=p):
        v = eval(code)
        lv = lit + sum(e) - M(v)
        if lv <= 4:
            yield v, lv


LOOK = defaultdict(list)
for sh in ALL:
    for v, lv in inst(sh):
        LOOK[odd(v)].append((sh, v, lv))
print("lookup odd parts:", len(LOOK), flush=True)
keep = []
for sh in L4:
    essential = False
    for v, lv in inst(sh):
        if not any(s2 != sh and v2 <= v and l2 <= lv for (s2, v2, l2) in LOOK[odd(v)]):
            essential = True
            break
    (keep.append(sh) if essential else None)
    print(("ESSENTIAL " if essential else "redundant ") + sh, flush=True)
print(f"level-4 shapes: {len(L4)}; essential (bounded check): {len(keep)}")
