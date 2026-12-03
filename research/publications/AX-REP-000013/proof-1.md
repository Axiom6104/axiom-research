> Exploratory research draft. The arguments below have not been independently verified.

# Theorem (2,2,0): for Form2 × Form2 with γ = 0, wt ≤ 8
Consolidated draft, task 38, 2026-12-03. Self-reviewed only and NOT independently reviewed.
The proof combines hand lemmas with one finite computation (the gap_rb.py receipt, exec 0dc7c479…).

## Statement
Let x and y be positive integers of 2-level ≤ 2, i.e. x and y satisfy the Lean predicate `Band`
(`TopForm` or `Form2`; see `reference/proofs/lean/AxiomIC/Two/Level2Class.lean`, `band_invariant`).
Suppose γ(x,y) := ⌈log₂x⌉ + ⌈log₂y⌉ − ⌈log₂xy⌉ = 0. Then wt(xy) ≤ 8. The bound is sharp:
13·195 = 2535 = 100111100111₂ has wt 8 and γ = 0.

Consequence: the (2,2,0) product case in level3_lemmas.md (Lemma P) satisfies wt ≤ 8.
This does not settle level 3 as a whole. The (1,3,0) case and the flattened multi-factor
cases (Lemma F) are handled elsewhere and are only partly done.

## 0. Reduction to odd parts
Write x = 2^c·a and y = 2^d·b with a and b odd. Then wt(xy) = wt(ab) and γ(x,y) = γ(a,b),
because clog(2^c n) = c + clog n.

**Odd-part list.**
- From TopForm, the odd part is 1 or L(k) = 2^k+1.
- From Form2 (Level2Forms.lean, lines 17–22):
  - L: odd part 2^k+1, or 1 when s = m.
  - A: odd part A(a,y) = 2^(a+y) + 2^y + 1, with a = m−c−g ≥ 1 and y = g ≥ 1.
  - B: odd part B(α,y) = (2^α+1)(2^(α+y)+1), with y = β−α ≥ 1.
  - C, g ≥ 1: odd part C(y) = 2^(4+y) + 2^(1+y) + 3, with y = g.
  - C, g = 0: odd part 21 = A(2,2).
  - D: odd part 135.
- If the odd part a is 1, then t_a = 0 and γ = 0 is impossible by R2. (In any case wt(ab) = wt(b) ≤ 4.)

**Dependency, to be checked by the reviewer:** "2-level ≤ 2" must coincide with the hypothesis
of `band_invariant` (2^ones < 4·val).

## 1. Hand lemmas
For an odd n > 1, write n = 2^k(1+t_n) with t_n ∈ (0,1). Then clog n = k+1.

- **R2.** γ(a,b) = 0 ⇔ ab > 2^(k_a+k_b+1) ⇔ (1+t_a)(1+t_b) > 2.
  - Proof: ab lies in (2^(k_a+k_b), 2^(k_a+k_b+2)), and ab is odd and > 1, so it is not a power of 2.
  - (The receipt also asserts R2 on every pair it enumerates.)
- **P1.** wt n ≤ 4 ⇒ t_n ≤ 1/2 + 1/4 + 1/8 = 7/8.
- **P2.** Let g1(n) be the gap between the top two bits of n. Then t_n < 2^(1−g1).
  - By R2 and P1, γ = 0 gives 1+t_a > 2/(15/8), so t_a > 1/15. Hence 2^(g1−1) < 15, so g1 ≤ 4.
  - The same holds for b.
  - g1 equals k for L(k), a for A, α for B, and 3 for C.
- **D-exclusion.** t_135 = 7/128. R2 would need t_other > 256/135 − 1 = 121/135 > 7/8, which contradicts P1.
  - The receipt agrees: 0 γ0 pairs involve D.
- **Dimension reduction.** With g1 ∈ {1..4} fixed, each factor family has at most one free
  parameter y ≥ 1. Every bit exponent has the form c + εy with ε ∈ {0,1}:
  - L(k): {0, k}
  - A(a,·): {0, y, a+y}
  - B(α,·): {0, α, α+y, 2α+y}. These are distinct because y ≥ 1.
  - C: {0, 1, 1+y, 4+y}
  - Write M_f for the largest constant c in the family: M_f = k, a, 2α, 4 respectively.
- **FT (finite type).** ab = Σ_{i,j} 2^(p_i+q_j). This sum has ≤ 16 terms, and each exponent occurs with multiplicity ≤ 4.
  - Define the coarse type as the sorted exponent list with consecutive gaps capped at T = 5.
  - Split the list into clusters at gaps ≥ 5. A cluster with base E and span s has value ≤ 16·2^(E+s).
    So its bits lie in [E, E+s+4], strictly below the next cluster's base.
  - Clusters therefore never interact. wt(ab) is the sum of the cluster weights, and each cluster's value is determined by its uncapped (< 5) internal gaps.
  - Since ab < 2^(E_max+2) with E_max = k_a+k_b, γ = 0 ⇔ bit E_max+1 of ab is set. Only the top cluster decides this.
  - So the coarse type determines (wt(ab), [γ = 0]).
  - (The receipt's check found 0 FT conflicts on 5633 coarse types. That is consistent with the lemma but does not prove it.)
- **Labeled type.** The labeled type is the sorted list of (exponent, label (i,j)) with label tie-break, together with the capped gaps. It determines the coarse type.
  - Two parameter points have the same labeled type iff, for each consecutive pair I→J in the order, ℓ_IJ = e_J − e_I keeps its exact value when < 5, and stays ≥ 5 otherwise.
  - Reason: a list that is nondecreasing, with label-increasing ties, is the unique sorted order.
  - ℓ_IJ = Δc + δ₁y + δ₂z with δ ∈ {−1,0,1}² and |Δc| ≤ D_c := M_fa + M_fb. Put K := D_c + 5.
- **Shift Lemma.** Every point (y,z) can be moved, without changing its labeled type, to a point with y, z ≤ 2K+2.
  - Step 1: if y, z ≥ K+2, move to (y−1, z−1).
    - If δ₁+δ₂ = 0, then ℓ is unchanged.
    - If δ₁+δ₂ ≥ 1, then δ·(y,z) ∈ {y, z, y+z} ≥ K+2. So ℓ ≥ 7, and after the move ℓ ≥ 6.
    - If δ₁+δ₂ ≤ −1, then ℓ ≤ −7. That is impossible for a consecutive pair.
  - Step 2: if z ≤ K+1 and y ≥ 2K+3, move to (y−1, z).
    - If δ₁ = 0, then ℓ is unchanged.
    - If δ₁ = 1, then the value is in {y, y+z, y−z}, which is ≥ K+2. So ℓ ≥ 7, and after the move ℓ ≥ 6.
    - If δ₁ = −1, then ℓ < 0, which is impossible.
    - The case with y and z swapped is symmetric. The 1-D case (the partner is L) is the same as Step 2 with no z.
  - Each step lowers y+z and keeps the parameters ≥ K+1 ≥ 1. Steps stop only when min ≤ K+1 and max ≤ 2K+2. ∎
  - Over all family pairs, D_c ≤ 8+8 = 16. So K ≤ 21 and 2K+2 ≤ 44.

## 2. Finite check (gap_rb.py, receipt exec 0dc7c47906984de09d2f3c687ffa4323, state passed)
The script enumerates all ordered family pairs with g1 ≤ 4: L(1..4), A(1..4,·), B(1..4,·), C, and D (as a control).
For each pair it covers free parameters ≤ 2K+2 (its own K), and up to +8 beyond that for the shift checks.

| Requirement | Receipt | Pass |
|---|---|---|
| P2 sanity violations (g1 ≤ 8, free ≤ 12) = 0 | 0 | ✅ |
| FT conflicts = 0 | 0 (5633 coarse types) | ✅ |
| Shift failures = 0 | 0 of 56600 steps; every out-of-box γ0 point reduced into the box with equal (wt, γ0) | ✅ |
| OVERALL max wt over γ0 pairs in box ≤ 8 | 8, attained at A(1,2)·B(1,5)=13·195 | ✅ |
| Asserts (formulas, wt = #exponents, R2, anchors) | "DONE asserts passed" | ✅ |

Box sizes: 2095 γ0 pairs, of which 0 involve D.

Maximum wt for each ordered shape pair:

| Pair | Max wt |
|---|---|
| AA | 7 |
| AB, BA, BB, BC, CB | 8 |
| AC, CA, AL, LA, BL, LB | 4 |
| LL | 2 |

There are no C×C or C×L pairs; R2 excludes these as well, since (39/32)² < 2 and (3/2)(39/32) < 2.

## 3. Proof of the theorem
- Take a γ0 pair (a,b) of odd parts.
- By §0 and the D-exclusion, both a and b lie in L, A, B or C. By P2, their g1 parameters are ≤ 4.
- By the Shift Lemma, some (a′,b′) in the same family pair, with free parameters ≤ 2K+2, has the same labeled type.
- By FT, wt(a′b′) = wt(ab) and γ(a′,b′) = 0. So (a′,b′) is one of the 2095 enumerated box pairs.
- The receipt shows that each of these has wt ≤ 8. ∎

## Uncertainty / what a reviewer should check
1. **The hand proofs of FT and Shift, especially the tie handling.** This is the core of the argument. The receipt's shift-step check is only finite corroboration. The script tests single steps (labeled type and (wt, γ0) preserved) on the extended box, and it also reduces every out-of-box γ0 point.
2. **The completeness of the odd-part list (§0)** relative to the level-2 definition used in Lemma P.
3. **Script correctness (gap_rb.py).** The script is small, and it asserts the closed formulas against bit-exponent lists for y < 70.
4. **Status.** This is a theorem modulo (1) and (3), backed by a finite exhaustive check that the hand reduction makes sufficient. It is not Lean-formalized. A Lean version would be feasible as `decide` over the box plus the two lemmas.
