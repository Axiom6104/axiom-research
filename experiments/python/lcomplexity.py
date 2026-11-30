"""Exact l-complexity (Zhang, arXiv:2411.19364).

For an integer l >= 2 and n a positive multiple of l, ||n||_l is the least
number of copies of l needed to write n with +, * and parentheses.
We index by t = n / l and compute f(t) = ||l t||_l.

Recurrence (same proof as proofs/informal/recurrence.md; every subexpression
value is a multiple of l and >= l, so no factor equals 1 and every part of a
split is strictly smaller):
    f(1) = 1
    f(t) = min( f(a) + f(t-a)              for 1 <= a <= t/2,
                f(a) + f(b)                for a <= b, l*a*b = t )
[value l*t = (l a)(l b)  <=>  t = l a b].

Lower bound used for exact pruning: an expression with k copies of l has
value <= l^k (leaf: l; x + y <= x y for x, y >= 2; products multiply), hence
l t <= l^f(t), i.e. f(t) >= lb(t) := min{k >= 1 : l^(k-1) >= t}.
"""

from __future__ import annotations

from typing import List


def lcomplexity_reference(l: int, T: int) -> List[int]:
    """f[t] = ||l t||_l for 1 <= t <= T; unpruned O(T^2)."""
    f = [0] * (T + 1)
    if T >= 1:
        f[1] = 1
    for t in range(2, T + 1):
        best = t  # l + l + ... + l
        for a in range(1, t // 2 + 1):
            v = f[a] + f[t - a]
            if v < best:
                best = v
        if t % l == 0:
            s = t // l
            a = 1
            while a * a <= s:
                if s % a == 0:
                    v = f[a] + f[s // a]
                    if v < best:
                        best = v
                a += 1
        f[t] = best
    return f


def _lb_table(l: int, T: int) -> List[int]:
    lb = [0] * (T + 1)
    k, cap = 1, 1  # cap = l^(k-1)
    for t in range(1, T + 1):
        while cap < t:
            k += 1
            cap *= l
        lb[t] = k
    return lb


def lcomplexity_pruned(l: int, T: int) -> List[int]:
    lb = _lb_table(l, T)
    INF = 10 ** 9
    f = [INF] * (T + 1)
    if T >= 1:
        f[1] = 1
    for t in range(1, T + 1):
        if t >= 2:
            best = min(f[t], t)
            lbh = lb[(t + 1) // 2]
            a = 1
            while a <= t // 2 and lb[a] + lbh < best:
                v = f[a] + f[t - a]
                if v < best:
                    best = v
                a += 1
            f[t] = best
        # push products l*d*t for 1 <= d <= t
        d = 1
        while d <= t and l * d * t <= T:
            v = f[d] + f[t]
            if v < f[l * d * t]:
                f[l * d * t] = v
            d += 1
    return f


def lcomplexity_bruteforce(l: int, T: int) -> List[int]:
    """Independent check: value sets of expressions with exactly k copies of l."""
    N = l * T
    V = [set(), {l}]
    f = [0] * (T + 1)
    f[1] = 1
    found = 1
    k = 1
    while found < T:
        k += 1
        Vk = set()
        for i in range(1, k // 2 + 1):
            for x in V[i]:
                for y in V[k - i]:
                    if x + y <= N:
                        Vk.add(x + y)
                    if x * y <= N:
                        Vk.add(x * y)
        V.append(Vk)
        for v in Vk:
            t = v // l
            if f[t] == 0:
                f[t] = k
                found += 1
    return f
