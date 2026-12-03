> Exploratory research draft. The arguments below have not been independently verified.

# AX-IC-0008 at level 3: a 2-complexity level-3 value has binary weight ≤ 8
Consolidated draft, task 40, 2026-12-03. Hand proof plus two finite computations.
**Self-reviewed only. NOT independently reviewed. NOT Lean-checked.**
This covers **level 3 only**. It does not prove the universal conjecture AX-IC-0008 (all levels); level ≥ 4 is open.

## Statement
Notation:
- ‖n‖ is the 2-complexity: the fewest leaves equal to 2 in a {+,×} tree with value n.
- M(n) = ⌈log₂ n⌉ − 1, and level(n) = ‖n‖ − M(n).
- clog = ⌈log₂·⌉.
- Every tree value is even, and level(n) ≥ 1, since a k-leaf tree has value ≤ 2^k.

**Theorem L3.** If n is even and level(n) = 3, then wt(n) ≤ 8.
- With Zhang Cor 2 and Cor 4 (levels 1 and 2; Lean `zhangCor2_holds`, `zhangCor4_holds`), this gives AX-IC-0008 for every n with level ≤ 3: wt(n) ≤ 2^level(n).
- Sharpness (finite evidence): level-3 values of weight 8 exist, e.g. signature ((1,1,1,1),2) from the task-34 receipt, such as 3·5·9·17 = 2295 with wt 8. (I did not re-derive the level of this specific value by hand.)

The proof needs no induction on level. Only level ≤ 2 results (Cor 2/4, Form2) and the sum lemmas S/S3 are used.

## Dependencies
1. **External / Lean:**
   - Zhang Cor 2 (level 1 ⇒ wt ≤ 2) and Cor 4 (level 2 ⇒ wt ≤ 4), both Lean.
   - The Form2 classification of level-2 values (`Level2Class.lean` / `Level2Forms.lean`, `band_invariant`).
   - The elementary facts ‖ab‖ ≤ ‖a‖+‖b‖, wt(ab) ≤ wt(a)wt(b), and clog(2^k m) = k + clog m.
2. **Hand lemmas (this campaign):**
   - S, S3 (level3_lemmas.md; checkpoints/task34_receipt_flat.md)
   - F (level3_lemmas.md, task 33)
   - G (lemma_G_grouping.md)
   - Theorem (2,2,0) (proof_220_form2.md)
   - G3 (below)
3. **Finite computations (exact, stdlib Python):**
   - gap_rb.py, receipt exec 0dc7c47906984de09d2f3c687ffa4323: passed (for proof_220).
   - gap_f130.py, receipt exec de9c2b18a43b4225af0ea30849df1a0d: passed (for G3 and G2(e)).

## 1. Top split: sum or product
Take a minimal tree T for n.
- **Root +:** Lemma S gives wt(n) ≤ 5. Proof sketch: v = x + y with M(x) ≥ M(y), b = ‖y‖ ≤ 3, δ = M(v) − M(x) ∈ {0,1}, and 3 = e(x) + b − δ.
  - b = 1: δ = 0 and e(x) = 2, so wt ≤ 4 + 1.
  - b = 2: wt ≤ 3 or ≤ 5.
  - b = 3: wt ≤ 4.
- **Root ×:** go to §2.

**Lemma S3** (refined shapes; used in G3). If u is level-3, sum-topped, wt(u) ≥ 4 and u > 24, then u = x + 2 with x of level 2 and M(x) = M(u).
- b = 2 gives wt ≤ 3 or a level-1 contradiction.
- b = 3 gives wt ≤ 3 or u ≤ 24.
- Even u ≤ 24 have wt ≤ 3.

## 2. Flattening (Lemma F)
- Flatten the root ×-chain: n = f₁⋯f_k. Each f_i is the leaf 2 or a sum-topped minimal subtree, with e_i = level(f_i) and ‖f_i‖ = k_i.
- Let Γ = Σ clog f_i − clog n ≥ 0. Then **level(n) = Σ(e_i − 1) + 1 + Γ**, so at level 3, **Σ(e_i − 1) + Γ = 2**.
- Powers of 2 have level 1 and contribute 0 to Γ, so we drop them.
- A non-power factor has odd part u_i > 1.
- A level-1 non-power factor has odd part 2^s + 1 (Cor 2).

## 3. Grouping (Lemma G)
**G0.** For any bipartition S ⊔ S^c of the factors:
- ‖n‖ ≤ ‖P_S‖ + ‖P_{S^c}‖ ≤ Σ k_i = ‖n‖, so P_S is computed minimally by its sub-chain.
- Hence level(P_S) = Σ_S(e_i − 1) + 1 + Γ_S, and level(n) = level(P_S) + level(P_{S^c}) − 1 + γ, with γ = Γ − Γ_S − Γ_{S^c} ∈ {0,1}.
- So every bipartition is a value-level 2-factor split with pattern (ℓ_S, ℓ_{S^c}, γ).
- Patterns:
  - **Good:**
    - (1,2,1) and (2,1,1): wt ≤ 2·4, by Cor 2/4.
    - (2,2,0): wt ≤ 8 by Theorem (2,2,0).
  - **Bad:** (1,3,0) and (3,1,0).

**G1.** For odd u > 1, let λ(u) = frac log₂ u. Then Γ_S = |S| − 1 − ⌊Σ_S λ⌋.
- For 2^s + 1, λ ≤ log₂(3/2) < 0.585.

**G2.** The signatures are the multisets of (e_i − 1) summing to 2 − Γ, over the non-power factors. Let j be the number of level-1 non-power factors.
- (a) **(3; 0):** n = 2^a·u₃ with u₃ sum-topped, so wt ≤ 5 (Lemma S).
- (b) **(3, 1^j; 0), j ≥ 1:** the split {f₃} | rest has all Γ = 0, so rest is level 1 and its odd part is 2^s + 1. This is the **sum-topped (1,3,0)** case, handled in §4.
- (c) **(2, 2, 1^j; 0):** put the two level-2 factors on opposite sides, giving (2,2,0).
- (d) **(2, 1^j; 1), j ≥ 1:** the split {f₂} | rest has γ + Γ_rest = 1, giving (2,1,1) or (2,2,0).
- (e) **(1^j; 2):** j ≥ 3, and by G1, j ≤ 7.
  - j = 3: wt ≤ 8.
  - j = 4: any 2|2 split works.
  - j = 5: a good 2|3 split exists, by the pair/triple λ-argument.
  - j = 6, 7: a 3|(j−3) split has both Γ's equal to 1 and γ = 0, giving (2,2,0).
  - Finite corroboration: gap_f130 PART3 checked every level-1 multiset with s ≤ 9 and j ≤ 8. Residual 0; Γ = 2 never occurs at j = 8; Γ = 2 counts are {3:154, 4:68, 5:20, 6:4, 7:1}.

## 4. G3: sum-topped (1,3,0)
Setting:
- The odd part of n is X·w, with X = 2^s + 1 (s ≥ 1).
- u is the level-3 sum-topped factor, with w = its odd part, and γ(X, w) = 0.

**Case wt(u) ≤ 4:** wt ≤ 2·4 = 8.

**Case wt(u) = 5:**
- By S3, u = x + 2 with x of level 2. Since wt(x) ≤ 4 (Cor 4), we get wt(x) = 4 and x ≡ 0 mod 4, with no carry.
- The Form2 shapes of weight 4 are B, C (g ≥ 1) and D. So w = u/2 has exponent set:
  - **B(α):** {0, d′, d′+α, d′+α+y, d′+2α+y}
  - **C:** {0, d′, d′+1, d′+1+y, d′+4+y}
  - **D:** {0, d′, d′+1, d′+2, d′+7}

  Here d′, y ≥ 1. These formulas are asserted against the closed forms in gap_f130 for d′, y < 40.
- **R2.** Write w = 2^k(1+t). Then γ = 0 ⇔ (1+2^−s)(1+t) > 2.
- **P2′.** From R2, t > (1−2^−s)/(1+2^−s) ≥ 1/3. Also t < 2^(1−g1), where g1 is the gap between the top two bits. Hence g1 ≤ 2.
  - g1 = 3 for C and 5 for D, so C and D are excluded.
  - g1 = α for B, so α ∈ {1, 2}.
- **T1.** Let r be the length of the top run of w. Then w < 2^(M+1)(1 − 2^−(r+1)), while γ = 0 needs w > 2^(M+1)(1 − 1/(2^s+1)). Hence 2^(r+1) > 2^s + 1, so r ≥ s.
  - Since r ≤ wt(w) = 5, we get s ≤ 5.
- **FT** (coarse type, gaps capped at T = 5):
  - Xw is a sum of 10 powers of two, and each exponent appears at most twice.
  - A cluster with base E and span σ has value < 16·2^(E+σ). Its bits lie in [E, E+σ+3], which is below the next cluster's base.
  - Therefore the coarse type determines wt(Xw). It also determines [γ = 0], which holds iff bit E_max+1 is set, and that bit lies in the top cluster.
- **Shift Lemma** (proof_220 §1, with parameters (d′, y)):
  - Each product exponent is c + ε·(d′, y), with ε ∈ {(0,0), (1,0), (1,1)} and c ∈ [0, s+2α]. So consecutive differences are Δc + δ·(d′, y), with δ ∈ {−1,0,1}², δ ≠ (1,−1), and |Δc| ≤ D_c = s + 2α ≤ 9.
  - With K = D_c + 5, steps (−1,−1) when both are ≥ K+2, and (−1,0) / (0,−1) when one is ≥ 2K+3 and the other ≤ K+1, preserve the labeled type. Hence they preserve (wt, γ0).
  - They end in the box d′, y ≤ 2K+2 ≤ 30.
- **Finite check (gap_f130 PART1b):** s ≤ 5, α ≤ 2, the full box. Result: 415 γ0 pairs, **max wt = 6**, witness s=1, α=1, d′=2, y=1, X=3, w=61, Xw=183=10110111₂.
  - Corroboration:
    - 0 FT conflicts over 659 coarse types.
    - 0 failures over 5950 shift steps.
    - Every out-of-box γ0 point reduces into the box with equal (wt, γ0).
- **Independent brute force (PART2, no FT/Shift):** all families, s ≤ 8, d′, y ≤ 60. Result: 3847 γ0 pairs, **max 6**, weight histogram {2:3, 3:5, 4:5, 5:121, 6:3713}.
- **PART1a** (sanity box s ≤ 10, d′, y ≤ 24, B α ≤ 8, C, D): 679 γ0 pairs, 0 violations of P2′ or T1, 0 cases of toprun < s.
- Hence wt ≤ 6 ≤ 8 in G3. ∎

## 5. Proof of Theorem L3
- Root +: wt ≤ 5 (§1).
- Root ×: flatten (§2), then:
  - signatures (a), (c), (d), (e) reach a good pattern (§3), so wt ≤ 8;
  - (b) is G3, so wt ≤ 6. ∎

## 6. Uncertainty / reviewer checklist (weakest first)
1. **G0 and Lemma F's identity.** This is short but central. Check that the flattened factors' subtrees are minimal, and that ‖P_S‖ = Σ_S k_i justifies the level formula for P_S.
2. **S3's use of "x level 2 ⇒ x is a shifted Form2/TopForm value".** Check against `band_invariant`. Also check completeness of the weight-4 shapes (B, C with g ≥ 1, D).
3. **FT/Shift tie handling** (proof_220 §1, reused in G3 with ≤ 2 multiplicity). The receipts only corroborate this; they do not prove it.
4. **Theorem (2,2,0)** is itself an unreviewed claim (proof_220_form2.md).
5. **Script correctness:** gap_rb.py and gap_f130.py. Both are small and stdlib-only, with closed formulas asserted against exponent lists, and R2 asserted on every pair.
6. **Observed slack:** flattened (1,3,0) peaks at 6, both in the receipt and in the task-34 table. Flattened (2,2,0) peaks at 7 in the task-34 table (‖n‖ ≤ 52). That is finite evidence that the bounds are not tight there. Weight 8 comes only from ≥ 3 non-power factors.

## Failed / superseded approaches (kept; see checkpoints)
- FA-9: weight-only induction for (1,3,0) fails, by the arithmetic counterexample in level3_lemmas.md. This was resolved by flattening.
- FA-G1: a multi-parameter Shift Lemma per factor multiset fails (cancelling forms y₁ + y₂ − y₃). Lemma G makes it unnecessary.
- The task-34 hand block analysis for G3 needed corrections. It was replaced by FT+Shift.
