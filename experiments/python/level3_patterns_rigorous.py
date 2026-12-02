"""Rigorous check that level-3 validity is constant on each truncated exponent pattern.

For a shape with exponents e_1..e_p, v = 2^(sum e) * r(u), u_i = 2^(-e_i), where r is a
polynomial in the u_i with NONNEGATIVE coefficients (each P multiplies the leading term).
Cost k = lit + sum e, so level = k - M(v) = lit + 1 - ceil(log2 r).  On a region
{e_i = c_i (fixed) for i in F, e_i >= T for i not in F}, r is increasing in each u_i, so it
ranges over (C, r_max] where C = r at u_i = 0 (i not in F) (an infimum, not attained) and
r_max = r at u_i = 2^-T.  Level is constant on the region iff ceil(log2) is constant on
(C, r_max], i.e. iff r_max <= 2^(floor(log2 C) + 1).  All arithmetic exact (Fractions).

For every shape and threshold T (from the truncation experiment), every pattern in
{1..T-1, ">=T"}^p is checked; we report the patterns where validity is NOT constant.

Usage: python experiments/python/level3_patterns_rigorous.py
"""
import itertools
import re
from fractions import Fraction

import sympy as sp

SHAPES_T = {  # shape: threshold T found by the truncation experiment (2026-12-01)
    "(2+P)*(2+P*(2+P)*(2+P))": 6, "(2+P)*(2+P)*(2+P*(2+P))": 7, "(2+P)*(2+P*(2+P*(2+P)))": 5,
    "2+P*(2+P)*(2+P*(2+P))": 4, "(2+P*(2+P))*(2+P*(2+P))": 5, "((2+P)*(2+P)+2)*(2+P)": 6,
    "(2+P)*(2+P*(2+P))+2": 4, "2+P*(2+P)*(2+P)*(2+P)": 5, "(2+P)*(2+P)*(2+P)*(2+P)": 9,
    "(2+P)*(2+P)*(2+P)+2": 5,
    # free shapes (valid everywhere); checked with T = 1 (all exponents >= 1)
    "2+P*(2+P*(2+P))": 1, "(2+P)*(2+P*(2+P))": 1, "2+P*(2+P)*(2+P)": 1,
    "(2+P)*(2+P)*(2+P)": 1, "(2+P)*(2+P)+2": 1,
}


def floor_log2(q):  # q a positive Fraction
    n, d = q.numerator, q.denominator
    k = n.bit_length() - d.bit_length()
    while Fraction(2) ** k > q:
        k -= 1
    while Fraction(2) ** (k + 1) <= q:
        k += 1
    return k


def ceil_log2(q):
    k = floor_log2(q)
    return k if Fraction(2) ** k == q else k + 1


total_bad = 0
wmax = [0]; wfail = [0]
for sh, T in SHAPES_T.items():
    p = sh.count("P")
    lit = len(re.findall(r"2", sh))
    us = sp.symbols(f"u0:{p}", positive=True)
    expr = sh
    for i in range(p):
        expr = expr.replace("P", f"(1/u{i})", 1)
    r = sp.expand(sp.cancel(sp.sympify(expr, locals={f"u{i}": us[i] for i in range(p)}) * sp.Mul(*us)))  # v / 2^(sum e), a polynomial in u
    poly = sp.Poly(r, *us)
    assert all(c >= 0 for c in poly.coeffs()), sh
    f = sp.lambdify(us, r, "math")  # not used for exact work
    bad = 0
    choices = list(range(1, T)) + [None]                 # None means ">= T"
    for pat in itertools.product(choices, repeat=p):
        sub_max = {us[i]: sp.Rational(1, 2 ** (T if c is None else c)) for i, c in enumerate(pat)}
        sub_inf = {us[i]: (0 if c is None else sp.Rational(1, 2 ** c)) for i, c in enumerate(pat)}
        rmax = Fraction(str(r.subs(sub_max)))
        # validity at the corner (all large exponents = T); by constancy, on the whole region
        valid = lit + 1 - ceil_log2(rmax) <= 3
        if all(c is not None for c in pat):
            pass                                         # a single point: trivially constant
        elif T == 1:
            # free shape: level <= 3 everywhere iff r > 2^(lit-3) everywhere; r > C (infimum)
            C = Fraction(str(r.subs(sub_inf)))
            if not (C >= Fraction(2) ** (lit - 3)):
                bad += 1
                print(f"  NOT valid everywhere: {sh}: C={C}")
            valid = True
        else:
            C = Fraction(str(r.subs(sub_inf)))
            if not (rmax <= Fraction(2) ** (floor_log2(C) + 1)):
                bad += 1
                if bad <= 3:
                    print(f"  NOT constant: {sh} pattern {pat}: C={C}, r_max={rmax}")
        if valid:
            # weight bound on the region: v = sum_a c_a prod P_i^a_i over the large P_i (small ones
            # plugged in); exponent vectors give distinct 2-powers only generically, so use
            # subadditivity wt(sum c_a 2^(..)) <= sum wt(c_a) -- valid for ALL large values.
            Ps = sp.symbols(f"P0:{p}", positive=True)
            vexpr = sh
            for i in range(p):
                vexpr = vexpr.replace("P", f"X{i}", 1)
            v = sp.sympify(vexpr, locals={f"X{i}": Ps[i] for i in range(p)})
            v = v.subs({Ps[i]: 2 ** c for i, c in enumerate(pat) if c is not None})
            large = [Ps[i] for i, c in enumerate(pat) if c is None]
            coeffs = sp.Poly(sp.expand(v), *large).coeffs() if large else [sp.expand(v)]
            wb = sum(bin(int(c)).count("1") for c in coeffs)
            wmax[0] = max(wmax[0], wb)
            if wb > 8:
                wfail[0] += 1
                if wfail[0] <= 5:
                    print(f"  weight bound {wb} > 8: {sh} pattern {pat}")
    total_bad += bad
    print(f"{sh:28s} T={T}: patterns {len(choices) ** p}, non-constant: {bad}")
print("TOTAL non-constant / non-valid patterns:", total_bad)
print("max subadditive weight bound over valid patterns:", wmax[0], "; patterns with bound > 8:", wfail[0])
