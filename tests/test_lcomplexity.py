"""Validation of the l-complexity implementations.

Oracles: expression enumeration (independent of the recurrence), the l = 1
analogue (not applicable: l >= 2 here), and statements from Zhang,
arXiv:2411.19364 (as read from the arXiv HTML on 2026-11-30):
  * ||54||_2 = 8 and ||216||_2 = 9 (text accompanying Question 3);
  * Theorem 1 (classification of ||n||_2 = m+1 and m+2,
    m = ceil(log2 n) - 1, i.e. 2^m < n <= 2^(m+1));
  * Proposition 1: log_l n <= ||n||_l <= l log_l n - 1.
"""

from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))

from lcomplexity import (  # noqa: E402
    lcomplexity_bruteforce,
    lcomplexity_pruned,
    lcomplexity_reference,
)


@pytest.mark.parametrize("l", [2, 3, 4, 5, 6, 7])
def test_reference_matches_enumeration(l):
    T = 400
    assert lcomplexity_reference(l, T)[1:] == lcomplexity_bruteforce(l, T)[1:]


@pytest.mark.parametrize("l", [2, 3, 4, 5, 6, 7])
def test_pruned_matches_reference(l):
    T = 3000
    assert lcomplexity_pruned(l, T)[1:] == lcomplexity_reference(l, T)[1:]


def test_zhang_examples():
    f = lcomplexity_pruned(2, 200)
    assert f[54 // 2] == 8
    assert f[216 // 2] == 9


def _zhang_m1(n, m):
    if n == 2 ** (m + 1):
        return True
    return any(n == 2 ** m + 2 ** mp for mp in range(1, m))


def _zhang_m2(n, m):
    # (a) 2^m1 + 2^m2 + 2^m3, m = m1 > m2 > m3 >= 1
    for m2 in range(1, m):
        for m3 in range(1, m2):
            if n == 2 ** m + 2 ** m2 + 2 ** m3:
                return True
    # (b) four distinct powers, m1 > m2 > m3 > m4 >= 2, m1 + m4 = m2 + m3
    for m2 in range(2, m):
        for m3 in range(2, m2):
            m4 = m2 + m3 - m
            if 2 <= m4 < m3 and n == 2 ** m + 2 ** m2 + 2 ** m3 + 2 ** m4:
                return True
    # (c) 2^m1 + 2^(m1-3) + 2^m2 + 2^(m2-1), m = m1 >= m2 + 3 >= 6
    for m2 in range(3, m - 2):
        if m >= 6 and n == 2 ** m + 2 ** (m - 3) + 2 ** m2 + 2 ** (m2 - 1):
            return True
    # (d) 2^m + 2^(m-5) + 2^(m-6) + 2^(m-7), m >= 10
    if m >= 10 and n == 2 ** m + 2 ** (m - 5) + 2 ** (m - 6) + 2 ** (m - 7):
        return True
    return False


def test_zhang_theorem1_classification():
    T = 1 << 16  # even n up to 2^17
    f = lcomplexity_pruned(2, T)
    bad = []
    for t in range(2, T + 1):
        n = 2 * t
        m = (n - 1).bit_length() - 1  # 2^m < n <= 2^(m+1)
        c = f[t]
        assert c >= m + 1  # Proposition 1 lower bound (n > 2^m)
        if (c == m + 1) != _zhang_m1(n, m):
            bad.append(("m+1", n, c))
        if (c == m + 2) != _zhang_m2(n, m):
            bad.append(("m+2", n, c))
    assert bad == []


@pytest.mark.parametrize("l", [2, 3, 5])
def test_zhang_prop1_bounds(l):
    T = 5000
    f = lcomplexity_pruned(l, T)
    for t in range(1, T + 1):
        n = l * t
        # log_l n <= f  <=>  n <= l^f ;  f <= l log_l n - 1  <=>  l^(f+1) <= n^l
        assert n <= l ** f[t]
        assert l ** (f[t] + 1) <= n ** l
