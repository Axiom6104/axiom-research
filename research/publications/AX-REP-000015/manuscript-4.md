> Exploratory research draft. The arguments below have not been independently verified.

# Lemma G (grouping) — flattened level-3 products reduce to three 2-factor cases
Task 39, 2026-12-03. Hand proof, self-reviewed only, NOT independently reviewed.
This supersedes the plan to run a separate FT+Shift box for every factor multiset in Lemma F.
Per-multiset boxes turn out to be unnecessary, because sub-products are *values* and known value-level results apply to them.

## Setting (Lemma F, task 33)
- v is even and of level 3. T is a minimal tree with root ×. The flattened root chain is v = f_1⋯f_n.
- Each f_i is a leaf 2 or a sum-topped minimal subtree, with e_i = level(f_i).
- Γ_S := Σ_{i∈S} clog f_i − clog P_S, where P_S = Π_{i∈S} f_i.
- Factors whose value is a power of 2 have e = 1 and contribute 0 to Γ, since clog(2^k m) = k + clog m. They are dropped below, because they can be attached to either side of any split.
- "Non-power factors" are those whose odd part u_i > 1.

## G0. Sub-products are minimal, and the level identity holds for them
- For any partition S ⊔ S^c: ‖v‖ ≤ ‖P_S‖ + ‖P_{S^c}‖ ≤ Σ_S k_i + Σ_{S^c} k_i = ‖v‖, so equality holds throughout.
- Hence ‖P_S‖ = Σ_S k_i, and (same computation as Lemma F):
  - level(P_S) = Σ_S (e_i − 1) + 1 + Γ_S
  - level(v) = level(P_S) + level(P_{S^c}) − 1 + γ(P_S, P_{S^c}), where γ = Γ_{whole} − Γ_S − Γ_{S^c} ∈ {0,1}.
- **Consequence.** Every bipartition gives a 2-factor *value* split with level pattern
  (ℓ_S, ℓ_{S^c}, γ) ∈ {(1,2,1), (2,1,1), (2,2,0), (1,3,0), (3,1,0)}.
  - **Good patterns:**
    - (1,2,1) and (2,1,1): wt ≤ 2·4 = 8, by Cor 2 and Cor 4 (Lean) and wt(xy) ≤ wt(x)wt(y).
    - (2,2,0): wt ≤ 8 by proof_220_form2.md. This is a value-level theorem: any two level-≤2 values with γ = 0. Pending review.
  - **Bad pattern:** (1,3,0) / (3,1,0).

## G1. Γ in terms of fractional logs
- For odd u > 1, let λ(u) = frac(log₂ u) ∈ (0,1). Then **Γ_S = |S| − 1 − ⌊Σ_S λ_i⌋**, with S counted over non-power factors.
- Proof: clog u = ⌊log₂u⌋ + 1 for non-powers. P_S is odd and > 1, so it is not a power of 2.
- For a level-1 non-power factor u = 2^s + 1: λ = log₂(1 + 2^−s) ≤ log₂(3/2) < 0.585.
  - So a set of ≥ 3 such factors has Γ ≥ 1, because Σλ < 3·0.585 < 2.
  - A pair has Γ ∈ {0,1}, and any singleton has Γ = 0.

## G2. Signatures
At level 3, Σ(e_i − 1) + Γ = 2 (Lemma F). Let j be the number of level-1 non-power factors.
- (a) **(3; Γ=0), j = 0:** v's odd part is u₃. wt ≤ 5 by Lemma S. DONE.
- (b) **(3, 1^j; Γ=0), j ≥ 1:**
  - Split {u₃} | rest. Γ_{u₃} = 0 and Γ = 0, so Γ_rest = 0 and γ = 0. So rest is a level-1 value.
  - Cor 2 gives wt ≤ 2, so rest's odd part is 2^s + 1.
  - ⇒ This is the **sum-topped (1,3,0) case**: X·u₃ with X = 2^s + 1, u₃ a sum-topped level-3 value, γ = 0. See §G3.
- (c) **(2, 2, 1^j; Γ=0):**
  - Put the two level-2 factors on opposite sides, with the level-1 factors anywhere.
  - All Γ's are 0, so both sides have level 2 and γ = 0 → pattern (2,2,0). DONE (proof_220).
- (d) **(2, 1^j; Γ=1), j ≥ 1:**
  - Split {f₂} | rest. Γ_{f₂} = 0, so γ + Γ_rest = 1.
    - γ = 1 → pattern (2,1,1).
    - Γ_rest = 1 → pattern (2,2,0).
  - DONE. This includes (1,2,1), the case j = 1.
- (e) **(1^j; Γ=2):** Γ ≤ j − 1 gives j ≥ 3. G1 gives Γ ≥ j − 1 − ⌊0.585 j⌋, so j ≤ 7.
  - **j = 3:** wt ≤ 2³ = 8 directly.
  - **j = 4:** use any 2|2 split. Each pair has Γ ∈ {0,1} and Γ_p + Γ_q + γ = 2.
    - The patterns are (0,1,1), (1,0,1) and (1,1,0), i.e. levels (1,2,1), (2,1,1) and (2,2,0). All are good.
  - **j = 5:** use 2|3 splits. A triple has Γ ≥ 1.
    - The only bad pattern is pair Γ = 0 (Λ_pair ≥ 1) with triple Γ = 2 (Λ_triple < 1).
    - If every split were bad, every pair would have Λ ≥ 1, and every triple contains a pair, so Λ_triple > 1. Contradiction.
  - **j = 6, 7:** use a 3|(j−3) split. Both sides have Γ ≥ 1, and the total is 2, so both are 1 and γ = 0 → pattern (2,2,0).
  - DONE.
- In every case the factor levels satisfy e_i ≤ 3, because Σ(e_i − 1) ≤ 2.

## G3. The remaining case: sum-topped (1,3,0)
v_odd = X·u with X = 2^s + 1, u a sum-topped level-3 value, γ(X,u) = 0.
- **wt(u) ≤ 4:** wt ≤ 8. DONE.
- **wt(u) = 5:**
  - By Lemma S3, u = x + 2 with x a level-2 value. wt(x+2) ≤ wt(x) + 1 and wt(x) ≤ 4, so wt(x) = 4 with no carry.
  - Hence x ∈ Form2 (shifted) of shape B, C (g ≥ 1) or D; all of these are ≡ 0 mod 4.
  - Odd part of u, i.e. u/2, as bit-exponent sets:
    - **B:** {0, d', d'+α, d'+α+y, d'+2α+y}, with d' = d − 1 ≥ 1, α ≥ 1, y = β − α ≥ 1.
    - **C:** {0, d', d'+1, d'+1+g, d'+4+g}, with d' = e − 1 ≥ 1, g ≥ 1.
    - **D:** {0, d', d'+1, d'+2, d'+7}, with d' = h + 2 ≥ 2.
  - The task-34 hand block analysis and the gap_sat receipt already gave ≤ 6. That analysis needed several corrections, so it is now re-proved uniformly by FT + Shift:
  - **P2'.** Write w = u/2 = 2^k(1 + t). By R2, γ = 0 ⇔ (1 + 2^−s)(1 + t) > 2, so t > (1 − 2^−s)/(1 + 2^−s) ≥ 1/3.
    - Since t < 2^(1−g1), we get **g1(w) ≤ 2**.
    - g1 is α for B, 3 for C and 5 for D. So **C and D are excluded**, and B has α ∈ {1, 2}.
  - **T1.** γ = 0 ⇒ the top run of w has length r ≥ s.
    - Proof: w/2^M < 1 − 2^−(r+1) and 2^s/(2^s+1) = 1 − 1/(2^s+1). So r + 1 > log₂(2^s+1) > s.
    - Since r ≤ wt(w) = 5, we get **s ≤ 5**.
  - **FT** (T = 5, 2·5 = 10 terms < 16): the coarse type determines (wt, γ0), with the same proof as in proof_220 §1.
  - **Shift Lemma** (proof_220 §1), with two free parameters (d', y):
    - Product exponents are c + ε₁d' + ε₂y with ε ∈ {0,1}², and the constant c ∈ [0, s + 2α].
    - Set D_c = s + 2α ≤ 9 and K = D_c + 5. Every labeled type is realized with d', y ≤ 2K + 2 ≤ 30.
    - The lemma never used which factor carries each parameter. It only uses ε ∈ {0,1}² for every exponent, and that holds here.
  - ⇒ The max wt over all γ0 pairs equals the max over the finite box {s ≤ 5, α ≤ 2, d', y ≤ 2K+2}.
  - **Queued:** gap_f130.py.

## Status
If the gap_f130 receipt passes, AX-IC-0008 at level 3 follows from:
- Lemma S, Lemma S3 and Lemma F;
- Lemma G (this file);
- proof_220 (hand + gap_rb receipt);
- G3 (hand + gap_f130 receipt);
- Cor 2/4 (Lean), and the Form2 classification of level-2 values (Zhang Thm 1 / Level2Class.lean).

**Task 40:** the gap_f130 receipt (exec de9c2b18…) PASSED: G3 max wt is 6 and PART3 residual is 0. The consolidated proof is in proof_level3.md, which has been submitted as a claim for review.
This would be a complete proof sketch of the level-3 case: unreviewed, and not Lean-checked. It is not the universal conjecture AX-IC-0008, which covers all levels.
