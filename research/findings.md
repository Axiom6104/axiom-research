# Findings

Only what this project actually produced. Each finding is labelled for novelty.

## F-1: validated exact computational baseline, C(n) for n ≤ 10⁸ (2026-11-30)
- **What:** exact tables from three implementations that cross-check one another (`experiments/python/complexity.py`, `experiments/cpp/complexity.cpp`). See `results/2026-11-30-baseline-validation.md`.
- **Verification:**
  - Expression enumeration, the unpruned recurrence and the pruned recurrence agree for n ≤ 2000.
  - The pruned Python and C++ implementations agree for n ≤ 3·10⁶.
  - The C++ table matches OEIS A005245 (n ≤ 10⁴).
  - It matches all 60 A005520 entries ≤ 10⁸ and all 50 A000792 entries below 10⁸.
  - It matches Altman–Zelinsky Thm 1.6 exactly (368 numbers with δ < 1, n ≤ 10⁸).
- **Novelty:** none. This is infrastructure, and it reproduces known results.

## F-2: pruning-slack observation (2026-11-30)
- See AX-IC-0003. The evidence is weak and the statement is not yet precise. **Novelty:** unknown, probably known or trivial.
