"""Exact integer complexity C(n): reference and pruned implementations.

C(n) is the minimum number of 1's needed to write n using +, * and
parentheses.  Correctness of the recurrence used here is argued in
proofs/informal/recurrence.md:

    C(1) = 1
    C(n) = min( min_{1 <= a <= n/2} C(a) + C(n-a),
                min_{d | n, 2 <= d <= sqrt(n)} C(d) + C(n/d) )      (n >= 2)

Three implementations:

* ``complexity_reference(N)``: the recurrence verbatim, O(N^2).  Trusted
  baseline; nothing is pruned.
* ``complexity_pruned(N)``: same recurrence, additive splits pruned by an
  exact integer lower bound (see ``_lower_bound_table``).  Must agree with the
  reference wherever both run.
* ``complexity_bruteforce_expressions(N)``: enumerates the *values* reachable
  with exactly k ones, independently of the recurrence (it builds the sets
  V_k = {values of expressions with k ones} by combining V_i and V_{k-i}).
  This is an independent check of the recurrence itself.

All arithmetic is exact integer arithmetic.  No floating point is used.
"""

from __future__ import annotations

from typing import List


def complexity_reference(N: int) -> List[int]:
    """Return list c with c[n] = C(n) for 1 <= n <= N (c[0] unused = 0)."""
    if N < 1:
        return [0]
    c = [0] * (N + 1)
    c[1] = 1
    for n in range(2, N + 1):
        best = n  # 1+1+...+1 is always a valid expression
        for a in range(1, n // 2 + 1):
            v = c[a] + c[n - a]
            if v < best:
                best = v
        d = 2
        while d * d <= n:
            if n % d == 0:
                v = c[d] + c[n // d]
                if v < best:
                    best = v
            d += 1
        c[n] = best
    return c


def max_value_table(K: int) -> List[int]:
    """E[k] = the largest integer with complexity <= k, for 1 <= k <= K.

    Closed form (Guy 1986; OEIS A000792 for k >= 1):
        E(1) = 1, and for k >= 2:
        E(3m) = 3^m, E(3m+1) = 4*3^(m-1), E(3m+2) = 2*3^m.
    This closed form is *validated* (not assumed) by the test suite against
    computed tables; ``complexity_pruned`` relies on it only as a lower bound
    tool, and is itself cross-checked against ``complexity_reference``.
    """
    E = [0] * (K + 1)
    for k in range(1, K + 1):
        if k == 1:
            E[k] = 1
        elif k % 3 == 0:
            E[k] = 3 ** (k // 3)
        elif k % 3 == 1:
            E[k] = 4 * 3 ** ((k - 4) // 3)
        else:
            E[k] = 2 * 3 ** ((k - 2) // 3)
    return E


def _lower_bound_table(N: int) -> List[int]:
    """lb[n] = min{k : E(k) >= n}, an exact lower bound for C(n).

    Since E(k) is the largest integer of complexity <= k, any n > E(k)
    has C(n) > k.  lb is non-decreasing in n.
    """
    K = 1
    while max_value_table(K)[K] < N:
        K += 3
    E = max_value_table(K)
    lb = [0] * (N + 1)
    k = 1
    for n in range(1, N + 1):
        while E[k] < n:
            k += 1
        lb[n] = k
    return lb


def complexity_pruned(N: int) -> List[int]:
    """Same recurrence, but additive splits are pruned exactly.

    For a split n = a + (n-a) with a <= n/2 we have
        C(a) + C(n-a) >= lb[a] + lb[n-a] >= lb[a] + lb[ceil(n/2)],
    and lb[a] is non-decreasing in a, so once lb[a] + lb[ceil(n/2)] >= best
    no later a can improve ``best``.  Multiplicative splits are applied as a
    sieve: for every d >= 2 and e >= d with d*e <= N, relax c[d*e] when both
    factors are already final (d, e < d*e, so they are final by the time
    d*e is processed in increasing order).
    """
    if N < 1:
        return [0]
    lb = _lower_bound_table(N)
    INF = 10 ** 9
    c = [INF] * (N + 1)
    c[1] = 1
    for n in range(2, N + 1):
        best = c[n] if c[n] < n else n  # c[n] may hold a product relaxation
        half = (n + 1) // 2
        lb_half = lb[half]
        a = 1
        while a <= n // 2 and lb[a] + lb_half < best:
            v = c[a] + c[n - a]
            if v < best:
                best = v
            a += 1
        c[n] = best
        # push multiplicative relaxations forward from n as a factor
        # (pairs (d, n) with d <= n, both final now)
        d = 2
        while d <= n and d * n <= N:
            v = c[d] + best
            if v < c[d * n]:
                c[d * n] = v
            d += 1
    return c


def complexity_bruteforce_expressions(N: int) -> List[int]:
    """Independent check: grow the value sets V_k of expressions with k ones.

    V_1 = {1};  V_k = {x+y, x*y : x in V_i, y in V_{k-i}, 1 <= i < k}.
    Values > N are discarded, which is safe: + and * on positive integers
    never decrease, so a subexpression with value > N cannot be part of an
    expression with value <= N.  C(n) = least k with n in V_k.  Runs until all
    1..N are found; since C(n) <= n this terminates.
    """
    V: List[set] = [set(), {1}]
    c = [0] * (N + 1)
    c[1] = 1
    found = 1
    k = 1
    while found < N:
        k += 1
        Vk = set()
        for i in range(1, k // 2 + 1):
            for x in V[i]:
                for y in V[k - i]:
                    s = x + y
                    if s <= N:
                        Vk.add(s)
                    p = x * y
                    if p <= N:
                        Vk.add(p)
        V.append(Vk)
        for v in Vk:
            if c[v] == 0:
                c[v] = k
                found += 1
    return c


if __name__ == "__main__":
    import sys

    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    c = complexity_pruned(N)
    print(" ".join(str(c[n]) for n in range(1, N + 1)))
