"""Scope of the symbolic closure step for AX-IC-0010 (product cases with a level-1 factor).

Regions: (shape, pattern) with pattern entries = fixed exponent or None (">= T").
For the product (2+P)*S of the level-1 shape 2+P (exponent y) with each level<=3 region of a
level-3/level-2 shape S, compute rigorously (as in level3_patterns_rigorous.py) whether the
combined region has level <= 3 everywhere, nowhere, or mixed.  For valid regions, check
whether the canonical skeleton of (2+P)*S is in the shape list.  Regions with all exponents
fixed are finite points (checked numerically elsewhere); we count those separately.

Usage: python experiments/python/level3_symbolic_scope.py
"""
import itertools
import re
from fractions import Fraction

import sympy as sp

exec(open("experiments/python/level3_patterns_rigorous.py").read().split("total_bad = 0")[0])
L3 = dict(SHAPES_T)
L2 = {"2+P*(2+P)": 1, "(2+P)*(2+P)": 1, "(2+P)*(2+P*(2+P))": 4}
LISTED = set(L3) | set(L2) | {"P", "2+P"}


def canon(s):
    """Canonical skeleton string: flatten, sort children (as in level3_shapes.py)."""
    pos = 0

    def E():
        nonlocal pos
        t = [T_()]
        while pos < len(s) and s[pos] == "+":
            pos += 1
            t.append(T_())
        return ("+", t) if len(t) > 1 else t[0]

    def T_():
        nonlocal pos
        f = [F()]
        while pos < len(s) and s[pos] == "*":
            pos += 1
            f.append(F())
        return ("*", f) if len(f) > 1 else f[0]

    def F():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            v = E()
            pos += 1
            return v
        c = s[pos]
        pos += 1
        return c

    def flat(t, op):
        if isinstance(t, tuple) and t[0] == op:
            return [x for c in t[1] for x in flat(c, op)]
        return [t]

    def out(t):
        if not isinstance(t, tuple):
            return t
        op = t[0]
        kids = sorted(out(x) for x in flat(t, op))
        if op == "*":
            return "*".join("(" + k + ")" if "+" in k else k for k in kids)
        return "+".join(kids)

    return out(E())


def regions(shape, T):
    p = shape.count("P")
    choices = list(range(1, T)) + [None] if T > 1 else [None]
    return [(shape, pat) for pat in itertools.product(choices, repeat=p)]


def r_poly(shape):
    p = shape.count("P")
    us = sp.symbols(f"u0:{p}", positive=True)
    expr = shape
    for i in range(p):
        expr = expr.replace("P", f"(1/u{i})", 1)
    r = sp.expand(sp.cancel(sp.sympify(expr, locals={f"u{i}": us[i] for i in range(p)}) * sp.Mul(*us)))
    return r, us


def status(shape, pat, T):
    """'valid' / 'invalid' / 'mixed' for level <= 3 on the region."""
    r, us = r_poly(shape)
    lit = len(re.findall(r"2", shape))
    smax = {us[i]: sp.Rational(1, 2 ** (T if c is None else c)) for i, c in enumerate(pat)}
    sinf = {us[i]: (0 if c is None else sp.Rational(1, 2 ** c)) for i, c in enumerate(pat)}
    rmax = Fraction(str(r.subs(smax)))
    if all(c is not None for c in pat):
        return "valid" if lit + 1 - ceil_log2(rmax) <= 3 else "invalid"
    C = Fraction(str(r.subs(sinf)))
    lo = lit + 1 - ceil_log2(rmax)          # level at the corner (smallest level)
    # level is lit+1-ceil(log2 r) with r in (C, rmax]; largest level as r -> C+
    hi = lit + 1 - (floor_log2(C) + 1)
    if hi <= 3:
        return "valid"
    if lo > 3:
        return "invalid"
    return "mixed"


TY = 9
cnt = {"valid-listed": 0, "valid-unlisted-symbolic": 0, "valid-unlisted-point": 0,
       "invalid": 0, "mixed": 0}
examples = []
for S, T in list(L3.items()) + list(L2.items()):
    for (_, pat) in regions(S, T):
        if status(S, pat, max(T, 1)) != "valid":
            continue
        for y in list(range(1, TY)) + [None]:
            shape = "(2+P)*(" + S + ")"
            st = status(shape, (y,) + pat, max(T, TY))
            if st == "valid":
                c = canon(shape)
                if c in LISTED:
                    cnt["valid-listed"] += 1
                elif all(x is not None for x in (y,) + pat):
                    cnt["valid-unlisted-point"] += 1
                else:
                    cnt["valid-unlisted-symbolic"] += 1
                    if len(examples) < 10:
                        examples.append((c, (y,) + pat))
            else:
                cnt[st] += 1
print(cnt)
for e in examples:
    print("  needs rewrite:", e)
