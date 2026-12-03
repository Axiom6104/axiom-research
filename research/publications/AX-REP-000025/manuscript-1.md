> Exploratory research draft. The arguments below have not been independently verified.

# H-AF: the all-singletons-fail hypothesis for the Γ-bound (task 58, 2026-12-03)
Hand work, self-reviewed only. Finite evidence is not a theorem. Notation as in gamma_mincex.md and dcr_core_receipt.md §A3.

## Statement (conjecture, PRE-REGISTERED before any data)
**H-AF.** Let P = ∏_{i≤j}(2^{a_i}+1) have no γ=1 split, and suppose HR_i fails for every i, i.e. wt(P) > wt(P/X_i) for all i.
Then wt(P) ≤ 2^{Lf−1}.

## Why it matters (proved reduction, short)
- **H-AF ⇒ Γ-bound.** Take a least-j counterexample P, so wt(P) > 2^{Lf}.
  - By gamma_mincex.md §3, P has no γ=1 split and every HR_i fails.
  - H-AF then gives wt(P) ≤ 2^{Lf−1}, a contradiction. ∎
- The weaker statement "AF ⇒ wt(P) ≤ 2^{Lf}" is *equivalent* to the Γ-bound, given the induction.
  H-AF asks for an extra factor 2 of slack. If it holds, the slack may let a crude argument work without the induction hypothesis.
  That is the point of testing it.
- The Γ-bound, together with DCR, is the remaining level-≥4 input for AX-IC-0008 (dc_analysis.md). H-AF says nothing about DCR.

## Known data before the test
- **Tight instance (hand):** (1,2,2,2,2,2), P = 3·5^5 = 9375 = 2^13 + 1183.
  - 1183 = 10010011111₂ has weight 7, so wt(P) = 8.
  - L = 13, A = 11, m = 2, so Lf = 4. Then 2^{Lf−1} = 8 = wt(P), which is equality.
  - HR fails for both i: wt(3125) = 6 and wt(1875) = 7, both < 8 (FA-HR1).
- **Other FA-HR1 witnesses:**
  - (1,4,4,4,4,4): P = 3·17^5 = 4259571 = 2^22 + 65267, and wt(65267) = 13, so wt(P) = 14. m = 1 and Lf = 5, so 14 ≤ 16. **Consistent with H-AF.**
  - 5^7 = 78125 = 2^16 + 12589, with wt(12589) = 7, so wt = 8. m = 2 and Lf = 5, so 8 ≤ 16. **Consistent.**
  - These are only consistent *if* those tuples are AF in the receipt's sense. The receipt lists the AF tuples, so this can be checked.

## Decision rule (pre-registered)
Test: `dcr_a4.py`, counter AFhalf. Only COMPLETE j rows count.
- **GUARDS FAIL:** investigate the named lemma first. Nothing else is read.
- **AFhalf > 0 on a COMPLETE row:** H-AF is false. Record it as FA-AF1 with the witness.
  - Then fall back to measuring wt(P)/2^{Lf} on AF tuples. Any AF tuple at ratio 1 would be the extremal case for the Γ-bound.
- **AFhalf = 0 on every COMPLETE row:** H-AF is supported in range. This is finite evidence only.
  - Next hand step: try to bound wt(P) = 1 + wt(r) on AF tuples using s_i > 2^{a_i} for all i (DJ fails everywhere).
  - Start with j = 4, 5 where AF is nonempty.
- **AF = 0 everywhere:** check that the 9375 watch fired. If it did not, the enumeration is wrong, since 9375 must be AF (hand fact above).

## Hand partial facts on AF tuples (proved, from earlier lemmas)
1. s_i > 2^{a_i} for all i (contrapositive of DJ). So r < 2^{L−a_max} − 2^{2a_max} − 2^{a_max} (Identity S).
2. wt(P) > a_max (Cor W) and 3a_max < L (BIG).
3. Per-i deficit: wt(P) − wt(Q_i) = 1 + wt(s_i−1) − wt(s_i 2^{a_i} + s_i − 1) ≤ wt(s_i − 1) ≤ L − 2a_i.
   This uses wt(x+y) ≥ 1 for x+y ≥ 1 and SBL. It is too weak alone: it gives wt(P) ≤ 2^{Lf} + L − 2a_max under induction.

## Status
- H-AF is a conjecture, queued as dcr_a4.py.
- DCR Part B3 (all minimal factorizations, dcr_core2.py) is still unrun; it is deferred until a light B-only script can be queued.
