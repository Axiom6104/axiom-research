# Classification of 2-complexity level ≤ 3 (AX-IC-0010): a computer-assisted proof

**Status:** computer-assisted (Python with exact integer and rational arithmetic, plus sympy for polynomial identities). **Not formalized in Lean. Self-reviewed only; independent review is needed.** Completed 2026-12-02.

## Definitions
- For an expression E over {2, +, ×} with k twos and value v, its *level* is λ(E) = k − M(v), where M(v) = ⌈log₂ v⌉ − 1. Always λ(E) ≥ 1, and ‖v‖₂ − M(v) = min over E of λ(E).
- **Shapes.** A shape is one of the 19 skeletons S listed in `experiments/python/level3_closure_full.py`:
  - level 1: P and 2+P;
  - level 2: 2+P(2+P) and (2+P)(2+P);
  - level 3: the 15 shapes of AX-IC-0010, some of which also realize levels 1 and 2.

  Each P stands for 2^e with e ≥ 1. An *instance* is a choice of exponents. A *scaled instance* is 2^j × (instance), with j ≥ 0 and cost increased by j.
- A **region** of a shape is a set of exponent vectors: some coordinates are fixed, and the rest range over [T, ∞).

## Theorem (AX-IC-0010)
If an even n has ‖n‖₂ ≤ M(n) + 3, then n is a scaled instance of a shape, with cost at most ‖n‖₂.

**Corollaries:**
- **(T3)** wt(n) ≥ 9 ⇒ level(n) ≥ 4 ⇒ 8n ≤ 2^‖n‖₂. This is the statement taken as a hypothesis (from Thurber 1973) in Thm2ExtT.lean.
- **AX-IC-0011 for L = 3:** the mantissa bound.

## Proof
We prove a stronger claim by structural induction on E: every expression E with λ(E) ≤ 3 has a value that is a scaled instance of a shape, with cost ≤ k(E). The theorem follows by taking E optimal.

**Base.** E = 2 is the instance P with e = 1.

**Sum, E = A + B with val B ≤ val A.** Write a = val A, b = val B, n = a + b, k = k_A + k_B.
- **b ≤ 14.** We have b·n ≤ 2ab ≤ 2·2^(k_A + k_B) = 2^(k+1), and λ(E) ≤ 3 means n > 2^(k−3). Hence b < 16, and b is even.
- **A has level ≤ 3.** M(n) ≤ M(a) + 1 and k_B ≥ 1, so λ(A) = k_A − M(a) ≤ λ(E) + 1 − k_B ≤ 3. By induction, a = 2^j·w for an instance w with cost ≤ k_A − j.
- **Using optimal B is no loss.** Replacing B by an optimal expression for b (cost ‖b‖₂, listed as YEXPR) does not increase the cost.
- **Coverage.** So n is a member of a combined region "(S)+y" (if j = 0) or "P·(S)+y" (if j ≥ 1), and the check below applies.

**Product, E = A·B.** We have M(ab) ≤ M(a) + M(b) + 1, so λ(E) ≥ λ(A) + λ(B) − 1. Hence λ(A), λ(B) ≤ 3 and λ(A) + λ(B) ≤ 4.
- By induction, a = 2^i·w_a and b = 2^j·w_b for instances w_a, w_b. Then ab = 2^(i+j)·w_a·w_b.
- The combined region "(S_a)·(S_b)" contains the exponents of w_a·w_b, and its level computed from instance costs is ≤ λ(E).
- Pairs whose region minimum levels sum to more than 4 cannot reach level ≤ 3.

**The finite check.** `experiments/python/level3_closure_full.py`, run 3, 2026-12-02, verifies all of the following.
1. **Regions of the listed shapes.** All shapes and their exponent regions are enumerated, with thresholds T per shape from the truncation experiment. There are 6,252 regions of level ≤ 3.
2. **Each combined region is classified exactly.** Write v = 2^(Σe)·r(u), with u_i = 2^(−e_i) and r a polynomial with nonnegative coefficients (all shapes are multilinear). Then λ = lit + 1 − ⌈log₂ r⌉, and r ranges over (C, r_max]. This yields λ_min and λ_max on the region exactly. Regions with λ_min > 3 need nothing. Mixed regions are split, by fixing e = T and raising T, up to T = 12.
3. **Finite points (1,163,360).** An instance with the same odd part, value ≤ the source value, and level ≤ the source level is found by exact lookup. Then source = 2^δ·target with δ ≥ 0, at no greater cost.
4. **Unbounded regions (150,367).** A listed shape and an affine exponent map are found (heuristic search). Then the following are verified exactly:
   - (a) the polynomial identity target = 2^δ·source in z_i = 2^(x_i);
   - (b) target exponents ≥ 1 on the region;
   - (c) δ ≤ 0 on the region, i.e. the target is ≤ the source, so the source is an upward scaling of the target;
   - (d) λ_target − λ_source ≤ 0 on the region. This is an affine inequality, checked through its slopes and its corner value.

   Regions not closed are refined, as in step 2.
5. **Outcome:** **0 failures.**

All unbounded regions are handled by exact identities and inequalities valid for all exponents in the region, so the check covers every case. ∎

## Weight bound
`experiments/python/level3_patterns_rigorous.py` (exact) shows that every instance of level ≤ 3 has binary weight ≤ 8, for all exponents. It uses the same r-polynomial regions, with wt(v) ≤ Σ wt(coefficients) by subadditivity. Hence (T3).

## Trust base and caveats
- **Software trusted:** Python big-integer arithmetic, `fractions.Fraction`, and sympy's `expand`/`cancel` for the polynomial identities.
- **Search is untrusted, verification is not.** The search (sampling and candidate matching) is untrusted, but every accepted case passes exact checks (a)–(d).
- **History.** An earlier version (runs 1–2) omitted check (c). This was found in self-review and fixed; run 3 is the valid one.
- **Cross-check.** The classification reproduces the exact table: all 81,844 even n ≤ 2·10⁹ of level ≤ 3, with exact levels and 0 mismatches (`level3_table_crosscheck.py`).
- **Second arithmetic core.** A from-scratch exact polynomial class with no sympy (`level3_closure_verify2.py`) reproduces run 3 exactly, with 0 failures, and passes a mutation test.
- **What remains.** Independent human review of the case structure, and a Lean formalization.
