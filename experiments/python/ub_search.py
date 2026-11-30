"""Heuristic upper-bound search for 2-complexity of large even numbers.

UB(n) returns (cost, expr) with expr an explicit {2,+,*} expression of value n
using `cost` twos.  It is a HEURISTIC: it gives upper bounds only.  Every
reported result is re-verified by an independent evaluator (verify_certificates.evaluate).

Moves for even n beyond the exact table:
  * product  n = a * b,  a, b even (divisors from a partial factorization);
  * sum      n = y + (n - y), y small even (y <= YMAX), with a budget on the number
             of nested large additive steps (DEPTH).
For n within the exact table (n <= 2T) the exact optimum is used and the expression is
reconstructed from the table.

Usage (module): see experiments/python/ub_experiments.py
"""

from __future__ import annotations

import sys
from functools import lru_cache
from pathlib import Path

import numpy as np
import sympy

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
from certificates import reconstruct  # noqa: E402


class UBSearch:
    def __init__(self, table_path: str, ymax: int = 64, depth: int = 3,
                 max_divisors: int = 4000, factor_limit: int = 10 ** 7):
        self.f = np.memmap(table_path, dtype=np.uint8, mode="r")
        self.N = 2 * self.f.size
        self.ymax = ymax
        self.depth = depth
        self.max_divisors = max_divisors
        self.factor_limit = factor_limit
        self.memo = {}

    # exact part -------------------------------------------------------
    def exact(self, n):
        return int(self.f[n // 2 - 1])

    def exact_expr(self, n):
        return reconstruct(self.f, n)

    # divisors from a (possibly partial) factorization -----------------
    def even_factor_pairs(self, n):
        fac = sympy.factorint(n, limit=self.factor_limit)
        # cofactors left unfactored by `limit` are treated as atoms (still valid divisors)
        divs = [1]
        for p, e in fac.items():
            divs = [d * p ** k for d in divs for k in range(e + 1)]
            if len(divs) > self.max_divisors:
                break
        out = []
        for a in divs:
            b = n // a
            if a * b == n and a % 2 == 0 and b % 2 == 0 and a <= b:
                out.append((a, b))
        return out

    # main recursion ------------------------------------------------------
    def ub(self, n, d=None):
        """Return (cost, expr-builder) for even n >= 2.  expr built lazily."""
        if d is None:
            d = self.depth
        assert n % 2 == 0 and n >= 2
        if n <= self.N:
            return self.exact(n), ("exact", n)
        key = (n, d)
        if key in self.memo:
            return self.memo[key]
        best = (10 ** 9, None)
        for a, b in self.even_factor_pairs(n):
            ca, ha = self.ub(a, d)
            cb, hb = self.ub(b, d)
            if ha is not None and hb is not None and ca + cb < best[0]:
                best = (ca + cb, ("mul", (a, d), (b, d)))
        if d > 0:
            for y in range(2, self.ymax + 1, 2):
                cy = self.exact(y)
                if cy >= best[0]:
                    continue
                cx, hx = self.ub(n - y, d - 1)
                if hx is not None and cx + cy < best[0]:
                    best = (cx + cy, ("add", (n - y, d - 1), (y, self.depth)))
        # best[1] is None means: no bound found within the search budget (cost stays "infinite")
        self.memo[key] = best
        return best

    def expr(self, n, d=None):
        c, how = self.ub(n, d)
        assert how is not None, f"no bound found for {n}"
        if how[0] == "exact":
            return self.exact_expr(how[1])
        op, (a, da), (b, db) = how
        ea, eb = self.expr(a, da), self.expr(b, db)
        return f"({ea})*({eb})" if op == "mul" else f"{ea}+{eb}"
