"""Validation of the integer-complexity implementations.

Trust chain:
  1. complexity_bruteforce_expressions  (expression enumeration, no recurrence)
  2. complexity_reference               (the recurrence, unpruned)
  3. complexity_pruned                  (the recurrence, exactly pruned)
  4. external tables: OEIS A005245 b-file (n <= 10000), A005520, A000792
     (downloaded to data/external/, see data/external/SOURCES.md)
"""

from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))

from complexity import (  # noqa: E402
    complexity_bruteforce_expressions,
    complexity_pruned,
    complexity_reference,
    max_value_table,
)

EXT = ROOT / "data" / "external"


def read_bfile(name):
    out = {}
    for line in (EXT / name).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        k, v = line.split()
        out[int(k)] = int(v)
    return out


@pytest.fixture(scope="module")
def ref2000():
    return complexity_reference(2000)


@pytest.fixture(scope="module")
def pruned10k():
    return complexity_pruned(10000)


def test_small_known_values():
    # Hand-checkable: C(1..12)
    c = complexity_reference(12)
    assert c[1:] == [1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 8, 7]


def test_recurrence_matches_expression_enumeration(ref2000):
    brute = complexity_bruteforce_expressions(2000)
    assert brute[1:] == ref2000[1:]


def test_pruned_matches_reference(ref2000):
    pr = complexity_pruned(2000)
    assert pr[1:] == ref2000[1:]


def test_matches_oeis_A005245(pruned10k):
    oeis = read_bfile("b005245.txt")
    assert len(oeis) == 10000
    mism = [n for n in range(1, 10001) if oeis[n] != pruned10k[n]]
    assert mism == []


def test_max_value_closed_form_matches_oeis_A000792():
    oeis = read_bfile("b000792.txt")
    E = max_value_table(300)
    for k in range(1, 301):
        assert E[k] == oeis[k], k


def test_max_value_closed_form_matches_computation(pruned10k):
    # E(k) must be exactly the largest n <= 10000 with C(n) <= k, whenever
    # E(k) <= 10000.
    E = max_value_table(40)
    for k in range(1, 41):
        if E[k] > 10000:
            break
        largest = max(n for n in range(1, 10001) if pruned10k[n] <= k)
        assert largest == E[k], k


def test_smallest_of_each_complexity_matches_oeis_A005520(pruned10k):
    oeis = read_bfile("b005520.txt")
    smallest = {}
    for n in range(1, 10001):
        smallest.setdefault(pruned10k[n], n)
    # only complexities whose smallest witness is certainly <= 10000:
    for k, n in oeis.items():
        if n <= 10000:
            assert smallest[k] == n, k


def test_selfridge_lower_bound_exact(pruned10k):
    # 3^C(n) >= n^3  <=>  C(n) >= 3 log_3 n, checked in exact integers.
    for n in range(1, 10001):
        assert 3 ** pruned10k[n] >= n ** 3, n


def test_powers_of_two_and_three_smooth(pruned10k):
    # C(2^a 3^k) = 2a + 3k (a + k >= 1) for all such numbers <= 10000.
    a = 0
    while 2 ** a <= 10000:
        k = 0
        while 2 ** a * 3 ** k <= 10000:
            if a + k >= 1:
                assert pruned10k[2 ** a * 3 ** k] == 2 * a + 3 * k
            k += 1
        a += 1
