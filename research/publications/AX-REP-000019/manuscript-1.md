> Exploratory research draft. The arguments below have not been independently verified.

# Lemma T ("top plus two", distributivity) and Proposition P1 (task 50, 2026-12-03)
Hand proof. **Self-reviewed only. NOT independently reviewed. NOT in Lean.** Finite check queued: `lemma_t_check.py`.
This does NOT prove AX-IC-0008 at level 4. It closes one sub-family, (1,L,0) with sum-topped y, at every level, conditional on H_{<L}.

Notation as in lemma_SL_general.md:
- ‖n‖ is the 2-complexity, clog = ⌈log₂⌉, M = clog − 1, level = ‖n‖ − M.
- H_{<L} means: wt(n) ≤ 2^level(n) for all even n with level(n) < L.
- Product level formula: for a minimal split v = X·y, level(v) = level(X) + level(y) − 1 + γ, with γ = clog X + clog y − clog v ∈ {0,1}.

**Idea.** The trees X·(x+2) and X·x + X·2 have the same value. The second tree is not minimal, but it shows that X·x has cost at most ‖v‖ − 1. Earlier routes bounded wt(X·y) through wt(y) and so lost a factor of 2 (FA-9, FA-C0, FA-C1, FA-C2). This one bounds wt(X·x) directly by its *level*, so nothing is multiplied.

## Lemma T
Let v have level L ≥ 2, with a minimal product split v = X·y (‖v‖ = ‖X‖ + ‖y‖), where y has a minimal sum split y = x + 2 (‖y‖ = ‖x‖ + 1, x ≥ 2 even).

**(i) Non-crossing (any X).** Suppose clog(X·x) = clog v. Then level(X·x) ≤ L − 1, so under H_{<L}:
  wt(v) ≤ wt(Xx) + wt(2X) ≤ 2^(L−1) + wt(X).

*Proof.*
- ‖Xx‖ ≤ ‖X‖ + ‖x‖ = ‖v‖ − 1.
- So level(Xx) = ‖Xx‖ − clog(Xx) + 1 ≤ ‖v‖ − 1 − clog v + 1 = L − 1.
- Xx is even and ≥ 2, so H_{<L} applies.
- Finally v = Xx + 2X, and wt is subadditive. ∎

**(ii) Crossing (level-1 X, γ = 0).** Let X = 2^a(2^s+1) with s ≥ 1 and a ≥ 0, so clog X = a + s + 1. Let N = clog y, with γ = 0, i.e. clog v = a + s + 1 + N. Suppose clog(Xx) < clog v. Then:
- either y = 2^N and wt(v) = 2;
- or N ≥ s + 1, s ≤ wt(x), level(x) = L − 1, and wt(v) ≤ 1 + max(2, s).
Hence, under H_{<L}, wt(v) ≤ 1 + max(2, 2^(L−1)) = 2^(L−1) + 1.

*Proof.*
- **Setup.** γ = 0 means v > 2^(a+s+N), i.e. (2^s+1)(x+2) > 2^(s+N). Crossing means Xx ≤ 2^(a+s+N), i.e. (2^s+1)x ≤ 2^(s+N). Write Q = 2^(s+N)/(2^s+1) = 2^N − 2^N/(2^s+1). Then x ≤ Q < x + 2 = y.
- **If N ≤ s:** 2^N/(2^s+1) < 1, so y > 2^N − 1. Since y is even and y ≤ 2^N, y = 2^N, and wt(v) = wt(X) = 2.
- **If N ≥ s + 1:** 2^N/(2^s+1) < 2^(N−s), so x > 2^N − 2^(N−s) − 2.
  - x and 2^N − 2^(N−s) are both even, so x ≥ 2^N − 2^(N−s). Also x < 2^N.
  - So bits N−1, …, N−s of x are all set, and wt(x) ≥ s.
  - Also x > 2^(N−1), or x = 2^(N−1) with s = 1 and wt(x) = 1.
  - In the first case clog x = N, so level(x) = ‖y‖ − 1 − N + 1 = level(y) − 1 = L − 1. Here level(y) = L by the product level formula, since level X = 1 and γ = 0.
  - H_{<L} gives s ≤ wt(x) ≤ 2^(L−1).
- **Top stripping** (task 47 §4). Put u = (2^s+1)y − 2^(s+N). Then v = 2^a(2^(s+N) + u).
  - u > 0 since γ = 0.
  - u = (2^s+1)x + 2(2^s+1) − 2^(s+N) ≤ 2^(s+1) + 2, using the crossing condition.
  - u is even, and u < 2^(s+N) because N ≥ s+1 ≥ 2. So the bits are disjoint and wt(v) = 1 + wt(u).
  - If u ∈ {2^(s+1), 2^(s+1)+2}, then wt(u) ≤ 2. Otherwise u < 2^(s+1) is even, so wt(u) ≤ s. ∎

(If s = 0, X is a power of 2 and wt(v) = wt(y) ≤ wt(x) + 1 ≤ 2^(L−1) + 1.)

**Corollary T.** Assume H_{<L}, L ≥ 2. If v has a minimal (1,L,0) split X·y and y has a minimal sum split y = x + 2, then **wt(v) ≤ 2^(L−1) + 2.**
- This is exactly the H1 bound (task 47), proved for this sub-family.
- Hand checks:
  - **636** = 6·(104+2). Here 6·104 = 624 = 1001110000₂ with clog 10 = clog 636, so it is non-crossing. wt(624) = 4 ≤ 2², and wt(636) ≤ 4 + 2 = 6. Actual: 6, so the bound is tight.
  - **11772** = 6·1962. Here 6·1960 = 11760 = 10110111110000₂ with clog 14 = clog 11772, so it is non-crossing. wt(11760) = 8 ≤ 2³, giving wt ≤ 10. Actual: 10, tight. This assumes 1962 = 1960 + 2 is a minimal sum split, which the script checks.
  - **Crossing example (arithmetic only):** X = 6, N = 5. Then Q = 64/3, so x = 20, y = 22, v = 132 = 10000100₂, u = 2, and wt(v) = 2.

## Proposition P1 (sum-topped (1,L,0) at every level)
Assume H_{<L}, L ≥ 3. Let v have level L and a minimal split v = X·y with level(X) = 1 and γ = 0, where y is sum-topped. Then **wt(v) ≤ 2^(L−1) + 4 ≤ 2^L.**

*Proof.* level(y) = L. Apply Lemma S_L (lemma_SL_general.md) to y, with its minimal sum split y = x + z, b = ‖z‖:
- **(b) δ = 1:** wt(y) ≤ max(2, L), so wt(v) ≤ 2·max(2, L) ≤ 2^L for L ≥ 3.
- **(c) δ = 0, b ≥ 2:** wt(y) ≤ 2^(L−2) + 2, so wt(v) ≤ 2^(L−1) + 4 ≤ 2^L for L ≥ 3.
- **(d) δ = 0, b = 1:** then z = 2, and Corollary T gives wt(v) ≤ 2^(L−1) + 2.

Here wt(X) ≤ 2 by Zhang Cor 2. ∎

Remarks:
- In case (c) non-crossing, the same distributivity gives wt(v) ≤ wt(Xx) + wt(X)wt(z) ≤ 2^(L−b) + 2^b ≤ 2^(L−1) + 2. Only the (c)-crossing subcase keeps the +4. That is enough for AX-IC-0008, so it is not pursued.
- Conditional on H_{<L}, H1 therefore holds for every split of type (d). It also holds for (b), since 2·max(2, L) ≤ 2^(L−1)+2 for all L ≥ 3. It remains open only on (c)-crossing splits. This is not needed for AX-IC-0008.

## Consequences
1. **Theorem L3, §4 (G3) gets a short proof.**
   - In G3, the case wt(u) = 5 gives u = x + 2 minimal by S3, and the split {f₃}|rest is minimal by G0, with rest = 2^a(2^s+1) and γ = 0.
   - Corollary T at L = 3 uses only Cor 2 and Cor 4 (Lean) for H_{<3}. It gives **wt ≤ 6**, which is exactly the observed G3 maximum.
   - So the FT/Shift block and gap_f130 PART1b are **no longer needed for G3**. They are still used in proof_220 (Theorem (2,2,0)), so reviewer item 3 shrinks but does not vanish.
   - Weakest remaining link for this use: S3's claim that the minimal sum split is +2 with b = 1. Lemma S_L(d) gives this independently.
2. **FA-L4 reopen criteria (i) and (ii) are met, conditional on Theorem L3.**
   - The (1,4)-only HARD family (X·y, y sum-topped of level 4, wt 9) satisfies wt ≤ 2³ + 2 = 10 ≤ 16 by Corollary T.
   - No shape classification of weight-8 level-3 values is needed.
   - Criterion (iii) remains open: the c ≥ 2 fully-bad multisets, including the tight 17760240 = 6·10·34·8706 (wt 16), and the (2,3,0) pattern. **AX-IC-0008 at level 4 remains unproved.**
3. **Corollary R refinement** (conditional on H_{<L}, L ≥ 3): a least counterexample at level L is core, and none of its minimal (1,L,0) splits has a sum-topped y. So every (1,L,0) split has a product-topped y, which re-flattens, and the problem moves entirely to multi-factor flattenings.
   - Task 47 observed that (1)-only core values at L ≤ 4 have *only* sum-topped-y splits. If that holds in general, P1 closes the whole (1)-only core family. That observation is finite only.

## Generalized non-crossing form (for later, untested)
For any minimal v = Z·(x + w) with ‖x + w‖ = ‖x‖ + ‖w‖ and clog(Zx) = clog v:
- level(Zx) ≤ L − ‖w‖ + 1 − 1 = L − ‖w‖;
- wt(v) ≤ wt(Zx) + wt(Zw).

This might address (2,3,0) with a sum-topped level-3 side, since wt ≤ 2^(L−1) + wt(2Z) ≤ 8 + 4 = 12 at L = 4 when w = 2. The crossing case for level-2 Z needs a separate argument that has not been attempted.

## Uncertainty
- Self-reviewed only.
- Things to check:
  - (ii) the bound u ≤ 2^(s+1)+2 and the parity step x ≥ 2^N − 2^(N−s);
  - (i) that level(Xx) uses the *true* ‖Xx‖ ≤ ‖v‖ − 1 (an upper bound suffices, since H is monotone in level);
  - the use of S_L case labels in P1.
- Corollary T at L = 4 is conditional on Theorem L3, which is unreviewed.
