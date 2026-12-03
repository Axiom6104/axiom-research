"""Inverse evaluation of shapes: all exponent assignments e (e_i >= 1) with shape(e) == v.

Shapes are {2, P, +, *, ()} strings in which every sum has exactly one non-constant child
(other children are literal 2) and every product has at most one bare P (checked).
Products are solved over divisors of v (factorization of the odd part via sympy, cached).
Untrusted helper: anything found is re-verified by exact evaluation by the caller.
"""
from functools import lru_cache

import sympy


def tree(s):
    pos = 0
    idx = [0]

    def E():
        nonlocal pos
        t = [T()]
        while pos < len(s) and s[pos] == "+":
            pos += 1
            t.append(T())
        return ("+", tuple(t)) if len(t) > 1 else t[0]

    def T():
        nonlocal pos
        f = [F()]
        while pos < len(s) and s[pos] == "*":
            pos += 1
            f.append(F())
        return ("*", tuple(f)) if len(f) > 1 else f[0]

    def F():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            v = E()
            pos += 1
            return v
        c = s[pos]
        pos += 1
        if c == "P":
            i = idx[0]
            idx[0] += 1
            return ("P", i)
        return "2"

    return E()


@lru_cache(maxsize=200000)
def odd_divisors(o):
    return sorted(sympy.divisors(o))


def divisors_even(v):
    """All divisors d >= 2 of v that are even (shape values are even)."""
    a = (v & -v).bit_length() - 1
    o = v >> a
    out = []
    for d in odd_divisors(o):
        for k in range(1, a + 1):
            out.append(d << k)
    return out


def solve(t, v, limit=1000):
    """List of dicts {P-index: exponent} with value(t) == v (at most `limit` solutions)."""
    if v < 2:
        return []
    if t == "2":
        return [{}] if v == 2 else []
    if t[0] == "P":
        if v & (v - 1) == 0:
            return [{t[1]: v.bit_length() - 1}]
        return []
    op, ch = t
    if op == "+":
        const = sum(2 for c in ch if c == "2")
        rest = [c for c in ch if c != "2"]
        assert len(rest) == 1
        return solve(rest[0], v - const, limit)
    # product
    bare = [c for c in ch if isinstance(c, tuple) and c[0] == "P"]
    lits = sum(1 for c in ch if c == "2")
    others = [c for c in ch if c != "2" and not (isinstance(c, tuple) and c[0] == "P")]
    assert len(bare) <= 1
    if v % (2 ** lits):
        return []
    v //= 2 ** lits
    sols = []

    def rec(i, rem, acc):
        if len(sols) >= limit:
            return
        if i == len(others):
            if bare:
                if rem >= 2 and rem & (rem - 1) == 0:
                    d = dict(acc); d[bare[0][1]] = rem.bit_length() - 1
                    sols.append(d)
            elif rem == 1:
                sols.append(dict(acc))
            return
        for d in divisors_even(rem):
            if d > rem:
                break
            for s in solve(others[i], d, limit):
                acc2 = dict(acc); acc2.update(s)
                rec(i + 1, rem // d, acc2)
    rec(0, v, {})
    return sols
