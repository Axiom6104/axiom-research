> Exploratory research draft. The arguments below have not been independently verified.

# DC4 / Γ-family analysis (task 53, 2026-12-03). Hand work, self-reviewed only. Finite evidence ≠ theorem.

## 0. Receipt: dc_detail.py (exp 16, exec 1a9d9374…), read against dc_analysis.md §3
- GUARDS PASS at every summary K_done = 24, 28, 32, 36. The END PHASE/DONE lines are visible, so the run completed (K=36, values=1269984).
- Proof-check counters: CT = P1 = D_bd = SP_bd = **DCC = DCL = HZW = 0** at every K, so MATH PASS.
  **No FA-DCC.** Lemma DCC and level(ZW) <= L have no finite counterexample (||v|| <= 36).
- REPRO: ok at K = 24, 28, 32. L=4 DCC + DCR + DC4 = 11+6+0 = 17, 39+8+0 = 47 and 62+8+0 = 70, matching 17/47/70. At K=36 it reads n/a (no pin).
  none(L>=3) = 0.
- L=4 split at K=36:
  - T 14823 (max wt 10)
  - D 11773 (16, 17760240)
  - **DCC 74** (12, 16838640)
  - **DCR 8** (9, 265720)
  - **DC4 3** (16, 1075822560)
- **DCR is nonempty but frozen.** It holds 6 values at K=24 and 8 from K=28 to K=36, with max wt 9 (far below 16).
  - Y histogram (lZ=3): 14:3, 42:1, 74:1, 82:2, 98:2, 134:1, 146:3, 194:1. All Y <= 194, so it is consistent with the finite list.
  - Every listed DCR value has wt <= 9.
- **DC4 first appears at K=36. All 3 of its values are TIGHT (wt = 16 = 2^4):**
  - 1075822560 = 2^5·(2^16−1)(2^9+1). Atoms 6, 10, 34, 514, 1026, i.e. odd parts 2^a+1 with a = (1,2,4,8,9).
  - 2149548000 = 2^5·(2^16−1)(2^10+1), a = (1,2,4,8,10).
  - 4296998880 = 2^5·(2^16−1)(2^11+1), a = (1,2,4,8,11).
  - Weight check: (2^16−1)(2^t+1) = 2^(16+t) + (2^16 − 2^t − 1), which has weight 1+15 = 16 for 1 <= t <= 15.
- So **DC4 is a genuine equality family.** Any proof must be exact; there is no room for slack.

## 1. Formal Γ-reduction for DC4 (hand, unreviewed)
Take odd factors X_i = 2^(a_i)+1 (a_i >= 1, i = 1..j), with P = ΠX_i, A = Σa_i and m := ⌊log₂P⌋ − A = ⌊Σλ_i⌋.
- The atom tree v = 2^j·P = Π(2^(a_i+1)+2) costs A + 2j leaves, and M(v) = j + ⌊log₂P⌋.
  - So the **formal level** is Lf := j − m, and the true level(v) <= Lf.
- **Consequence:** AX-IC-0008 implies the **Γ-bound** wt(P) <= 2^(j − m), i.e. ⌊log₂P⌋ + log₂ wt(P) <= j + Σa_i.
  - So a Γ-bound violation would refute AX-IC-0008, at sizes far beyond the 10^8 table.
  - Conversely, for DC4 values whose minimal tree is the atom tree (level = Lf), the Γ-bound is exactly what DC4 needs.
- **Bipartitions.** For S ⊔ T: m − m_S − m_T ∈ {0,1}, and Lf = Lf(S) + Lf(T) − 1 + γ with γ = 1 − (m − m_S − m_T).
  - **γ=1 split ⇒ done by induction on j:** wt(P) <= wt(P_S)·wt(P_T) <= 2^(Lf(S)+Lf(T)) = 2^Lf.
  - A γ=1 split exists iff some proper nonempty S has frac(Λ_S) <= frac(Λ).
- **The tight example has NO γ=1 split** (hand computation):
  - Λ = 1.0028 with frac 0.0028.
  - Every singleton has λ >= λ(513) = 0.00282 > 0.0028.
  - Any subset containing all of {3,5,17,257} has frac 0.99998.
  - So in this case the Lemma-G grouping (seek a γ=1 split) **fails** (recorded as FA-G4 below). The only splits are γ=0 splits of the form (Lf, 1, 0).
- **Lemma R0 (non-overlap reduction, proved).** Let Q = P/X with X = 2^a+1 and n = bitlen(Q). If a >= n, then:
  - (2^n−1)(2^a+1) < 2^(n+a), so ⌊log₂P⌋ = n+a−1 and m_P = m_Q;
  - wt(P) = 2wt(Q), with no overlap.
  - Hence wt(P) <= 2·2^(Lf(Q)) = 2^(Lf(P)).
  - So the largest exponent can be assumed < bitlen of the rest (an overlap regime).
- **(L,1,0) identity (proved).** Let u be odd, k = ⌊log₂u⌋, X = 2^s+1, and suppose γ(X,u) = 0, i.e. u(2^s+1) >= 2^(k+1+s).
  - Write D = 2^(k+1) − u. Then (2^s+1)D <= 2^(k+1), and
    **wt(Xu) = wt(u) + 1 + wt(D−1) − wt(XD−1)**.
  - Uses wt(2^N − n) = N − wt(n−1) for 1 <= n <= 2^N.
  - Example: the tight case has u = 2^16−1, D = 1, so wt(Xu) = wt(u).
  - If wt(XD−1) >= wt(D−1)+1 for a suitable choice of X among the factors, then wt(P) <= wt(P/X) <= 2^Lf by induction (hypothesis H-R).
  - This is not automatic: s=1, D=3 gives wt(XD−1) = 1 < 2.
  - **NOTE:** this is the task-46 complement identity, so it is not new. FA-C0 already shows that Δ is unbounded over general u.
    H-R is narrower: u is itself a product of (2^a+1) factors. So H-R is a structural hypothesis, not binary arithmetic alone.

## 2. Queued: dc4_gamma.py (pure integer, no DP dependence except a small cross-check)
Exhaustive over nondecreasing tuples (a_1..a_j), j <= 9, with a per-j box (a <= 32/32/32/32/22/16/12/10).
- Checks the Γ-bound (VIOL).
- Detects γ=1 splits, and for the no-γ1 tuples tests H-R: does some i have wt(P) <= wt(P/X_i)?
- Guards:
  - pinned tight witnesses;
  - 0 <= m <= j−1;
  - a DP cross-check that true level <= Lf and AX-IC-0008 hold for v <= 3000;
  - the Lf split identity.

**Pre-registered reading:**
- **VIOL > 0:** refutes the Γ-bound, and hence AX-IC-0008. Re-verify the witness exactly before believing it.
- **VIOL = 0 and noG1-HRfail = 0:** proof route = induction on j. Use a γ=1 split, else a singleton with wt(P) <= wt(P/X).
  H-R still needs a proof, presumably via the (L,1,0) identity plus structure of D.
- **noG1-HRfail > 0:** the singleton reduction is insufficient. Study the witnesses and try pair/triple γ=0 splits.
- In every case this is finite evidence over a box. Lemma R0 removes the large-a regime only for the maximal exponent.
