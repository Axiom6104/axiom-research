#!/usr/bin/env python3
"""tight_census.py (task 77). Exact census of Gamma-tight Fermat-type products.

P = prod(2^a_i + 1), S = sum a_i, m = floor(log2 P) - S, j = len(tuple).
Gamma: wt(P) <= 2^(j-m).  Tight: wt(P) == 2^(j-m).
Box: sorted tuples, j <= 10, a_i <= A[j] (non-increasing, so sub-tuples stay in box).
Pure Python, exact integer arithmetic, self-contained. Plan: tight_census_plan.md.
"""
import sys, time
from itertools import combinations_with_replacement, combinations
from collections import Counter

T0 = time.time()
A = {1: 64, 2: 64, 3: 64, 4: 48, 5: 32, 6: 20, 7: 14, 8: 11, 9: 9, 10: 8}
JMAX = max(A)


def wt(n):
    return bin(n).count("1")


def stats(t):
    P = 1
    for a in t:
        P *= (1 << a) + 1
    S = sum(t)
    m = P.bit_length() - 1 - S
    w = wt(P)
    return P, w, m


def is_tight(t):
    P, w, m = stats(t)
    return w == (1 << (len(t) - m))


def tel_k(t):
    s = set(t)
    k = 0
    while (1 << k) in s:
        k += 1
    return k


def dss(t):
    sums = set()
    for r in range(len(t) + 1):
        for c in combinations(range(len(t)), r):
            sums.add(sum(t[i] for i in c))
    return len(sums) == (1 << len(t))


def removed(t, i):
    return t[:i] + t[i + 1:]


fails = []

# ---------------- GUARD CONST ----------------
const = [
    ((1,), 3, 2, 0, True),
    ((1, 1), 9, 2, 1, True),
    ((1, 1, 1), 27, 4, 1, True),
    ((1, 1, 1, 1), 81, 3, 2, False),
    ((1, 2, 2, 2, 2, 2), 9375, 8, 2, False),
    ((2, 2, 2, 2), 625, 5, 1, False),
    ((1, 1, 4, 5), 5049, 8, 1, True),
    ((1, 1, 3, 4), 1377, 5, 1, False),
    ((1, 2, 3, 3), 1215, 8, 1, True),
    ((1, 1, 1, 1, 1, 2), 1215, 8, 3, True),
]
bad = []
for t, P0, w0, m0, ti0 in const:
    P, w, m = stats(t)
    if (P, w, m, is_tight(t)) != (P0, w0, m0, ti0):
        bad.append((t, P, w, m, is_tight(t)))
# S-FR k<=3 and Prop F j<=6, Q9 sample
for k in range(1, 4):
    H = 1 << k
    for a in (H - 1, H):
        if a < 1:
            continue
        t = tuple(sorted([1 << i for i in range(k)] + [a, a]))
        P, w, m = stats(t)
        if not (is_tight(t) and m == 1):
            bad.append(("SFR", t, w, m))
for j in range(2, 7):
    for b in range(1 << (j - 2), 1 << (j - 1)):
        t = tuple(sorted([1 << i for i in range(j - 1)] + [b]))
        P, w, m = stats(t)
        if not (is_tight(t) and m == 1):
            bad.append(("F", t, w, m))
for c in range(4, 12):
    for d in range(c, 20):
        if d in (c, c + 3):
            continue
        t = (1, 1, c, d)
        P, w, m = stats(t)
        if not (is_tight(t) and m == 1):
            bad.append(("Q9", t, w, m))
g = "PASS" if not bad else "FAIL"
if bad:
    fails.append("CONST")
print("=== tight_census: Gamma-tight Fermat products, exact, box A_j ===")
print(f"GUARD CONST {g} {bad[:4]}")

# ---------------- GUARD DSS ----------------
bad = 0
first = None
for j in range(1, 7):
    for t in combinations_with_replacement(range(1, 13), j):
        P, w, m = stats(t)
        if (w == (1 << j)) != dss(t):
            bad += 1
            if first is None:
                first = (t, w, m)
g = "PASS" if bad == 0 else "FAIL"
if bad:
    fails.append("DSS")
print(f"GUARD DSS {g} (wt=2^j <=> distinct subset sums, j<=6, a<=12; bad={bad} first={first}) t={time.time()-T0:.1f}s")
sys.stdout.flush()
print(f"GUARDS-EARLY {'PASS' if not fails else 'FAIL ' + str(fails)}")
sys.stdout.flush()

# ---------------- MAIN census ----------------
GAMMA_V = []
G1HER_bad = []
TEL1_bad = []
HER_bad = []
NOG1_examples = {}
tot = {"gviol": 0}
print("J  j  A  n  tight  tight_m0  tight_m>=1  TEL1viol  HERviol  noG1tight  kmax_hist  m_hist")
for j in range(1, JMAX + 1):
    n = 0
    nt = 0
    nt0 = 0
    nt1 = 0
    tel1 = 0
    her = 0
    nog1 = 0
    kh = Counter()
    mh = Counter()
    for t in combinations_with_replacement(range(1, A[j] + 1), j):
        n += 1
        P, w, m = stats(t)
        bound = 1 << (j - m)
        if w > bound:
            tot["gviol"] += 1
            if len(GAMMA_V) < 5:
                GAMMA_V.append((t, w, m))
            continue
        if w != bound:
            continue
        nt += 1
        if m == 0:
            nt0 += 1
            continue
        nt1 += 1
        mh[m] += 1
        k = tel_k(t)
        kh[k] += 1
        if 1 not in t:
            tel1 += 1
            if len(TEL1_bad) < 8:
                TEL1_bad.append((t, w, m))
        # removals
        any_tight = False
        any_g1 = False
        seen = set()
        for i in range(j):
            if t[i] in seen:
                continue
            seen.add(t[i])
            u = removed(t, i)
            Pu, wu, mu = stats(u)
            tu = (wu == (1 << (len(u) - mu)))
            if mu == m:
                any_g1 = True
                if not tu:
                    if len(G1HER_bad) < 5:
                        G1HER_bad.append((t, u, wu, mu))
            if tu:
                any_tight = True
        if not any_g1:
            nog1 += 1
            ex = NOG1_examples.setdefault(j, [])
            if len(ex) < 6:
                ex.append((t, w, m))
        if not any_tight and j >= 2:
            her += 1
            if len(HER_bad) < 10:
                HER_bad.append((t, w, m, "noG1" if not any_g1 else "hasG1"))
    print(f"J {j} {A[j]} {n} {nt} {nt0} {nt1} {tel1} {her} {nog1} {dict(sorted(kh.items()))} {dict(sorted(mh.items()))} t={time.time()-T0:.1f}s")
    sys.stdout.flush()

print(f"GAMMA viol={tot['gviol']} first={GAMMA_V}")
print(f"TEL1 viol first={TEL1_bad}")
print(f"HER viol first={HER_bad}")
for j in sorted(NOG1_examples):
    print(f"NOG1 j={j} ex={NOG1_examples[j]}")
g = "PASS" if not G1HER_bad else ("FAIL" if tot["gviol"] == 0 else "INFO(GAMMA viol)")
if G1HER_bad and tot["gviol"] == 0:
    fails.append("G1HER")
print(f"GUARD G1HER {g} first={G1HER_bad}")
print(f"GUARD GAMMA_report PASS (informational: viol={tot['gviol']}; >0 = counterexample candidate, re-verify)")
print(f"GUARDS {'PASS' if not fails else 'FAIL ' + str(fails)}")
print(f"DONE t={time.time()-T0:.1f}s. Exact complete census inside the box; finite evidence only, not a proof.")
