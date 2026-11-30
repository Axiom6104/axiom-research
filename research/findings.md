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

## F-3: PO-1 formally verified in Lean 4 (2026-11-30)
- **What:** expression trees, C(n), the closed form of E(k), E(k) = max{n : C(n) ≤ k}, the Selfridge bound n³ ≤ 3^C(n), and C(3^m) = 3m.
- **Files:**
  - `proofs/lean/AxiomIC/{Basic,MaxValue}.lean`;
  - informal proof: `proofs/informal/PO-1_max_value_selfridge.md`.
- **Verification:**
  - Lean 4.36.0 with Mathlib v4.36.0 (`fc4f59e5`).
  - No `sorry` or `native_decide`.
  - `#print axioms` shows only propext, Classical.choice and Quot.sound.
- **Novelty:** none mathematically, since the result is classical. To the best of our knowledge this is a new *formalization*, based on a single search.

## F-4: AX-IC-0004, exact values in Zhang's open cases (2026-11-30)
- **Result:** ‖2^m 6^r‖₂ = m+3r for r ≤ 9 and ‖2^m 10^r‖₂ = m+4r for r ≤ 5, for all m. This settles r = 8, 9 and r = 5, which Zhang (2024) left open.
- **Status:** informally proved, pending review. The proof depends on Zhang Thm 1, and every finite case is machine-checked.
- **Novelty:** potentially original; it does not appear in the sources reviewed.

## F-5: AX-IC-0005, Zhang's Conjecture 2 disproved (2026-11-30)
- **Result:**
  - ‖2^m 6^r‖₂ ≤ m+3r−1 for all r ≥ 16;
  - ‖2^m 10^r‖₂ ≤ m+4r−1 for all r ≥ 10;
  - lim ‖6^r‖₂/r ≤ 47/16.
- **Status:** rigorous, by explicit certificates checked by a self-contained evaluator.
- **Novelty:** potentially original; it does not appear in the sources reviewed.

## F-6: assessment of RD-1, extending Altman's a ≤ 48 (2026-11-30)
- **What limits Altman's method is running time, not memory.**
  - The k = 48 run took about 20 h on a laptop, and each +1 roughly doubles it (Altman 2018, §6.4 and App. A, [FT]).
  - For pure powers of 2, He (2023) reports an exact search to 2^126.
- **Conclusion:** RD-1 as framed offers little marginal value on this hardware. Redirected to RD-6 (2-complexity), which produced F-4 and F-5.

## F-7: Zhang's Corollary 2 formally re-proved (2026-11-30, session 3)
- **Statement** (`zhangCor2_holds`): an expression with k twos and value v > 2^{k−1} has v = 2^k or v = 2^{k−1} + 2^c.
- **Consequence:** AX-IC-0004 now depends only on Zhang's Cor 4.
- **Novelty:** none mathematically, since it is Zhang's result. The formalization is independent.

## F-8: improved asymptotic bounds (2026-11-30, session 3)
- **Result:** λ₆ := lim ‖6^r‖₂/r ≤ 139/48 ≈ 2.8958 (was 47/16) and λ₁₀ ≤ 19/5 (was 39/10).
- **Method:** certificates for 2·3^48 and 2·5^30, found by heuristic search and verified independently and in Lean.
- **Novelty:** potentially original (follows from D1).
