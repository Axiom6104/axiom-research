# Computational record: baseline validation of C(n) for n ≤ 10⁸

- **Date:** 2026-11-30
- **Code commit:** `c97b09af027d53dfdf2b4d36f9460762617a4ca1`
- **Command:** `scripts/run_validation.sh` (N = 10⁸)
- **Hardware:** Apple M1 (8 cores), 8 GB RAM, macOS 14.6.1. Single-threaded.
- **Software:**
  - Apple clang 16.0.0, `-O2 -std=c++17`;
  - Python 3.15.2;
  - numpy 2.5.5;
  - pytest 9.2.0.
- **Determinism:** fully deterministic; no randomness.

## Algorithm
- The integer-complexity recurrence, with proof in `proofs/informal/recurrence.md`.
- Additive splits are pruned exactly using lb(m) = min{k : E(k) ≥ m}.
- Multiplicative splits are handled as a forward sieve.
- **Assumption:** the closed form of E(k) (Selfridge/Guy). It is validated, not proved here (PO-1).

## Exact output
```
== unit tests: 9 passed
   (expression enumeration = unpruned recurrence = pruned recurrence for n <= 2000;
    pruned = OEIS A005245 for n <= 10^4; E(k) = A000792 for k <= 300;
    Selfridge bound and C(2^a 3^k) = 2a+3k for n <= 10^4)
== C++ vs Python cross-check: N=3000000 mismatches=0
== N=100000000 max_C=60 additive_checks=987994056 smooth_checked=243 smooth_fail=0
A005520: checked 60 entries <= 100000000      -> all match
A005245: checked 10000 entries, mismatches [] 
A000792: checked 50 entries                    -> all match
== N=100000000: numbers with delta<1 (n>=2): 368; family members <= N: 368 -> ALL OK
== ALL VALIDATION PASSED
```

## Resources
- **C++ engine alone:**

  | N | Wall time | Peak RSS |
  |---|---|---|
  | 10⁶ | 0.01 s | 3 MB |
  | 10⁷ | 0.19 s | 21 MB |
  | 10⁸ | 4.56 s | 201 MB |

- **Full pipeline:** 17.1 s wall time, 642 MB peak RSS.
- **Scaling:** empirically about N^1.3. Additive checks average about 10 per n at 10⁸.

## Mutation check of the test suite
- **Bugs injected:** additive pruning tightened by 2 or 3, and a +1 error on products with factor 7. **Each made 3 tests fail.**
- **Pruning tightened by only 1:** **no failure for n ≤ 10⁴.** This is recorded as observation AX-IC-0003, not as a defect in the tests.

## Interpretation
- **What this establishes:** a trusted table of C(n) for n ≤ 10⁸, which serves as an oracle for later work.
- **What it does not establish:** anything new. Every checked fact was already known.
