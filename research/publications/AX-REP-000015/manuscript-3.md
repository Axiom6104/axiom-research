> Exploratory research draft. The arguments below have not been independently verified.

# Level-3 split lemmas (task 32, 2026-12-03). Hand proofs, unreviewed.

Notation: for a minimal tree T, e(T) = ‖val T‖ − M(val T) = level(val T); M(n) = ⌈log₂ n⌉ − 1.
Children of a minimal tree are minimal, so a child's e equals its level.
Assume Cor 4 (proved in Lean): level ≤ 2 ⇒ wt ≤ 4, and level 1 ⇒ wt ≤ 2 (Cor 2).

## Lemma S (sums). Proof complete modulo Cor 2/4.
Let v = x + y be a minimal top split of a level-3 value. Take M(x) ≥ M(y), let b = ‖y‖ (b ≤ 3 by P2), and let δ = M(v) − M(x) ∈ {0, 1}.
- Then 3 = e(x) + b − δ.
- **Case b = 1 (y = 2).**
  - If δ = 1, then x ≤ 2^m < x + 2 for some m, so x = 2^m (x is even). But that has level 1, giving e = 1 + 1 − 1 = 1 ≠ 3. Contradiction.
  - So δ = 0 and e(x) = 2, which gives wt v ≤ 4 + 1 = 5.
- **Case b = 2 (y = 4).** Either (e(x), δ) = (1, 0), giving wt ≤ 2 + 1, or (2, 1), giving wt ≤ 4 + 1 = 5.
- **Case b = 3 (y ∈ {6, 8}).** Then e(x) = δ, so e(x) = 1, giving wt ≤ 2 + 2 = 4.
- **Conclusion:** a level-3 value with wt ≥ 6 has only product minimal splits.

## Lemma P (products). Complete.
Let v = xy be a minimal top split. Set γ = ⌈log₂x⌉ + ⌈log₂y⌉ − ⌈log₂xy⌉ ∈ {0, 1}.
- Then e(v) = e(x) + e(y) − 1 + γ.
- For a level-3 value with e(x) ≤ e(y), the triple (e(x), e(y), γ) is one of (1,3,0), (2,2,0), (1,2,1).
- **Case (1,2,1).** wt ≤ 2·4 = 8 automatically, since wt(xy) ≤ wt(x)·wt(y).
- **Case (1,3,0) with x = 2^c.** wt v = wt y ≤ 8 by induction.

## The remaining cases for AX-IC-0008 at level 3
1. **(1,3,0)** with x = 2^c(2^s+1), s ≥ 1.
   - γ = 0 means y(2^s+1) > 2^(s+m), where 2^(m−1) < y ≤ 2^m. So y > 2^m·2^s/(2^s+1), i.e. y = 2^m − d with d < 2^m/(2^s+1).
   - Hence y has a long run of leading 1s, at least s of them (if d > 0), and multiplying by 2^s+1 causes heavy carrying.
   - **Not yet closed.**
2. **(2,2,0).** Both factors are level-2 forms (Zhang Cor 4 classification), with γ = 0.
   - Naive bound: wt ≤ 16.
   - This is a finite family of parametrized forms, so the case can be handled like `Level2Hard.lean`.
   - **Not yet closed.**

## Attempt 45 addendum (task 32, resumed): the (1,3,0) case. Hand derivation, unreviewed.
WLOG c = 0, since shifting by 2^c changes neither wt nor the case. Write X = 2^s + 1 with s ≥ 1, and 2^(m−1) < y ≤ 2^m.
- **Identity.** γ = 0 means Xy > 2^(s+m), and Xy ≤ 2^(s+m) + 2^m. Put d = 2^m − y; then d > 0, because y = 2^m would be level 1.
  - So Xy = 2^(s+m) + r with r = 2^m − dX ∈ (0, 2^m).
  - Hence **wt(v) = 1 + wt(r) = 1 + m − wt(dX − 1)**.
  - Also wt(y) = m − wt(d − 1). Since d < 2^m/X < 2^(m−s), the induction bound wt(y) ≤ 8 forces **s ≤ 8**.
- **FA-9 (weight-only induction fails here; arithmetic counterexample, not a level-3 one).**
  - Take s = 1, y = 3·2^(m−2) + Z, where Z has 6 set bits, pairwise at least 3 positions apart, and 3Z < 2^(m−2). Then wt(3Z) = 12.
  - Then wt(y) = 8, y lies in the γ = 0 band, and v = 3y = 2^(m+1) + 2^(m−2) + 3Z has wt = 2 + 12 = 14 > 8.
  - So the hypothesis "wt(y) ≤ 8" alone cannot close (1,3,0). The proof must use level-3 *structure* of y, e.g. that such sparse-tail y are not level 3.
- **Needed invariant (conjectural, to test on the receipt via band13):** level-3 y in the top band y > 2^m·2^s/(2^s+1) are rigid; for instance they are products, or are of bounded "tail weight". The band13 column max wt(y) per s gives finite evidence on this.

## Task 33 addendum: Lemma F (flattening). Hand proof, unreviewed.
Take a minimal tree T for v whose root is ×. Flatten the maximal ×-chain at the root, so that v = f_1 ⋯ f_n with n ≥ 2. Each f_i is a leaf (= 2) or a sum-topped subtree. Each subtree is minimal, so e(f_i) = level(f_i).
- Define Γ = Σ⌈log₂ f_i⌉ − ⌈log₂ v⌉. It is ≥ 0 and does not depend on bracketing. Factors that are powers of 2 contribute exactly; that is, Γ depends only on the odd parts u_i.
- **Identity:** level(v) = Σ e(f_i) − n + 1 + Γ.
  - Proof: k = Σ k_i, k_i = e_i + ⌈log₂ f_i⌉ − 1, and level(v) = k − ⌈log₂ v⌉ + 1.
- **At level 3:** Σ(e_i − 1) + Γ = 2. Lemma S bounds the weight of each sum-topped factor: wt ≤ 5 at e = 3, ≤ 4 at e = 2 (Cor 4), and ≤ 2 at e = 1.
- **Bound on non-power factors.** Write θ(u) = ⌈log₂u⌉ − log₂u ∈ (0, 1) for odd u > 1. Then Γ = Σθ(u_i) − θ(Πu_i) > Σθ(u_i) − 1.
  - For a level-1 factor u = 2^s + 1, θ = 1 − log₂(1 + 2^−s) ≥ 1 − log₂(3/2) ≈ 0.415.
  - So at level 3, the number of non-power level-1 factors is ≤ 7, and it is ≤ 4 when one factor has level 2.
- **Reduced problem (all cases (1,3,0), (2,2,0), (1,2,1) at once).** Show wt(Π u_i) ≤ 8 whenever:
  1. all u_i are odd parts of sum-topped minimal values, and
  2. Σ(e_i − 1) + Γ = 2.
  - The (1,3,0) difficulty (FA-9) disappears: a level-3 product y is no longer a black box of weight ≤ 8, but is flattened into its own factors.
- **Remaining gap.** The parameters s_i are unbounded, so the family is still infinite, and widely separated factors multiply without carries.
  - Expected strategy: the gap-splitting induction. If some factor's shift exceeds the bit-length of the rest, then wt(A·(2^S + 1)) = 2·wt(A), and A satisfies the same constraint with Γ' ≤ Γ − θ-loss. This pushes A to level ≤ 2, where Cor 4 applies.
  - **Not done.** Script `level3_flat.py` checks the identity exactly and tabulates the flattened factor signatures.

## Task 33, later in the session
For a sum-topped factor u in the (1,3,0) case, see checkpoints/task33_checkpoint.md:
- **T1:** s ≤ 4.
- **T2:** wt(Xu) = 1 + wt(L·X − 2^n).
- **T3:** s = 4 is closed.
- **T4:** gain = c + 1 − wt(d).
- **Open:** s ≤ 3 with a borrow run.

So a level-3 proof reduces to these two product cases plus induction. This is a reduction, not a proof.

## Task 39 update
Lemma G (lemma_G_grouping.md) reduces all flattened signatures to value-level splits.
- Patterns (1,2,1) and (2,2,0) go to proof_220.
- The one remaining case is sum-topped (1,3,0) with wt(u) = 5, handled by FT + Shift in gap_f130.py.
- Product-topped y in (1,3,0), the FA-9 issue, no longer arises.
The v3 receipt's tables `prodwt` and `band13` report which (wt x, wt y) → max wt v combinations actually occur, but only as finite evidence.
