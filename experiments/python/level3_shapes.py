import sys, pickle
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, "experiments/python")
from certificates import reconstruct
sys.setrecursionlimit(10000)
S = sys.argv[1]  # directory holding T1e9.bin (build/lcomplexity 2 1000000000) and lev3_odd.pkl
f = np.memmap(S + "/T1e9.bin", dtype=np.uint8, mode="r"); N = 2 * f.size
LEV = int(sys.argv[2]) if len(sys.argv) > 2 else 3
odd = pickle.load(open(S + f"/lev{LEV}_odd.pkl", "rb"))
def C2(n): return int(f[n // 2 - 1])
def M(n): return (n - 1).bit_length() - 1
def parse(e):
    pos = 0
    def E():
        nonlocal pos
        t = [T()]
        while pos < len(e) and e[pos] == '+': pos += 1; t.append(T())
        return ('+', t) if len(t) > 1 else t[0]
    def T():
        nonlocal pos
        fs = [F()]
        while pos < len(e) and e[pos] == '*': pos += 1; fs.append(F())
        return ('*', fs) if len(fs) > 1 else fs[0]
    def F():
        nonlocal pos
        if e[pos] == '(':
            pos += 1; v = E(); pos += 1; return v
        pos += 1; return '2'
    return E()
def flat(t, op):
    if isinstance(t, tuple) and t[0] == op: return [x for c in t[1] for x in flat(c, op)]
    return [t]
def shape(t, in_sum=False):
    if t == '2': return '2' if in_sum else 'P'
    op = t[0]
    if op == '*':
        fs = flat(t, '*'); k = sum(1 for x in fs if x == '2')
        rest = sorted(shape(x) for x in fs if x != '2')
        parts = (['P'] if k else []) + rest
        return parts[0] if len(parts) == 1 else '*'.join('(' + p + ')' if '+' in p else p for p in parts)
    ts = sorted(shape(x, True) for x in flat(t, '+'))
    return '+'.join(ts)
sig = Counter(); ex = defaultdict(list); first = {}
for o in odd:
    n = 2 * o
    while n <= N and C2(n) - M(n) != LEV: n *= 2
    if n > N: continue
    s = shape(parse(reconstruct(f, n)))
    sig[s] += 1; first.setdefault(s, (o, n))
    if len(ex[s]) < 3: ex[s].append(o)
print("distinct shapes:", len(sig))
for s, c in sig.most_common(60): print(f"{c:6d}  {s}   e.g. {ex[s]}")
pickle.dump((sig, dict(ex)), open(S + f"/shapes{LEV}.pkl", "wb"))
print("first occurrence (odd part, n):")
for s, (o, n) in sorted(first.items(), key=lambda kv: kv[1][1]): print(f"  n={n:>12}  odd={o:>10}  {s}")
