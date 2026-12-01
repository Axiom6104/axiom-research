# Adversarial audit: AX-IC-0004 and AX-IC-0005

**Date:** 2026-11-30. **Auditor:** Axiom, acting as a hostile referee.

**This is a self-audit; it is NOT independent review.** Its purpose is to find every place where a reader could be misled, and to fix or disclose each one.

## 1. Fidelity to the source
**Sources.** The primary sources were read as rendered page images (not through a summarizing tool):

| Version | File | SHA-256 |
|---|---|---|
| Published | P. Zhang, *The 2-complexity of even positive integers*, INTEGERS 24 (2024) #A109, `math.colgate.edu/~integers/y109/y109.pdf` (11 pp.; received 6/11/24, published 12/9/24) | `2e102f0321b6789353b4a7e4554554b3710c0cc03ff19e258eefd863cbe72fd4` |
| arXiv | arXiv:2411.19364v1 PDF | `8f2453d883bba1c414e621759cd96c6253b1376417995098332ac5376479f499` |

On page 2, the definition, Theorem 1, Theorem 2 and Conjecture 2 are **identical** in the two versions. Earlier sessions relied on WebFetch summaries; these checks supersede them.

| Item (published p.) | Zhang's text | Our formal / informal counterpart | Verdict |
|---|---|---|---|
| Definition (p. 2) | "Given a positive integer n ∈ lℤ⁺, define … ‖n‖_l as the minimal number of l's that are needed to express n in terms of l using only addition and multiplication (and parentheses)", plus the recursive form | `C2 n := sInf {k \| ∃ e, val2 e = n ∧ e.ones = k}` over binary {+,×} trees with leaves 2. `C2_two_eq` and `C2_isLeast_split` prove the recursive form | ✅ faithful |
| Theorem 2 (p. 2) | "(1) ‖2^m·6^r‖₂ = m+3r for 1 ≤ r ≤ 7, and m+3r−1 ≤ ‖2^m·6^r‖₂ ≤ m+3r for 8 ≤ r ≤ 9; (2) ‖2^m·10^r‖₂ = m+4r for 1 ≤ r ≤ 4, and m+19 ≤ ‖2^m·10^5‖₂ ≤ m+20." "For m ≥ 0" | Our extension determines r = 8, 9 and r = 5 | ✅ "open cases" is accurate |
| Conjecture 2 (p. 2) | "For m ≥ 0 and r ≥ 1, ‖2^m·6^r‖₂ = m+3r and ‖2^m·10^r‖₂ = m+4r." | `zhang_conj2_six_false : ¬∀ m r, 1 ≤ r → C2 (2^m*6^r) = m+3*r`. Refuting either conjunct refutes the conjecture | ✅ quantifiers match (m : ℕ includes 0) |
| Corollary 2 (p. 6) | "Let n ∈ 2ℤ⁺. If n is not expressible as a sum of (one or) two powers of 2, then log₂ n + 1 ≤ ‖n‖₂." | `zhang_cor2_literal` (literal: `Real.logb`, ¬∃a, n=2^a, ¬∃a b, n=2^a+2^b). It is **re-proved**, not assumed | ✅ |
| Corollary 4 | — | **No longer used anywhere** in the unconditional results | n/a |
| Questions 2, 4 (p. 10) | Q2(2): "For l not divisible by 3, ‖(3l)^r‖_l = 3r … (Note that … l = 2 is one of the cases of Conjecture 2.)" Q4: "For l = 2, should one expect Conjecture 2 to hold in a more general form, i.e., ‖2^m·(2^u+2)^r‖₂ = m+(u+1)r for all m ≥ 0, u ≥ 2, and r ≥ 1?" | `zhang_q2_2_l2_false`, `zhang_q4_false` (instances u = 2, 3, 4) | ✅ quantifiers match; presented as immediate corollaries |

## 2. Formal statements: hostile checks
1. **Junk values.** `C2 n = 0` when n is odd or 0. Could a theorem hold vacuously through a junk value?
   - Every main theorem concerns 2^m·6^r or 2^m·10^r with r ≥ 1. These are even and ≥ 6, so `C2` is genuine there.
   - In `lim_six`/`lim_ten`, the index r = 0 gives `C2 1 = 0`. It is used only to make subadditivity hold at index 0, and does not affect the limit.
   - **No issue.**
2. **Natural-number subtraction.**
   - `m + 3*r - 1` with r ≥ 16 never truncates.
   - `wt (q - 1)` is only used with q ≥ 3.
   - **No issue.**
3. **Hypotheses.**
   - The unconditional theorems (`C2_two_pow_mul_six_pow_eq`, `…ten…`, `zhang_conj2_*_false`, `lim_*`) have **no hypotheses** beyond the stated ranges.
   - The older conditional versions (taking `ZhangCor2`, `ZhangCor4`) are kept for the record but superseded.
   - `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` (see `proofs/lean/audit.expected`).
4. **Trusted computation.**
   - `decide` is kernel-checked. `native_decide` is **not** used (the source scan is in `scripts/verify_lean_package.sh`).
5. **Generated proofs.**
   - `SumCases*.lean` and `SpecificBounds.lean` come from Python generators, which are untrusted. Lean checks every proof.
   - Their sync with the generators is part of the verification script.
6. **Equality versus inequality in Theorem A.**
   - The upper bound is constructive (`C2_six_pow_le`).
   - The lower bound is `L3U`, valid for all s ≥ 1.
   - Equality is stated only for s = m + r ≥ r. This matches Zhang's form 2^m·6^r.
   - The paper says equality holds for 2^s 3^r only when s ≥ r. That is correct, and computation confirms that strict inequality can occur for s < r (‖2·3³‖₂ = 8).

## 3. Informal manuscript versus formal statements
| Manuscript (`papers/2complexity/main.tex`) | Lean | Status |
|---|---|---|
| Theorem 1.3 (A) | `C2_two_pow_mul_six_pow_eq`, `C2_two_pow_mul_ten_pow_eq` | ✅ unconditional (since commit `b3c3baf`) |
| Theorem 1.4 (B): inequalities | `C2_two_pow_mul_six_pow_le`, `…ten…`, `zhang_conj2_*_false` | ✅ |
| Theorem 1.4 (B): limits exist, ∈ [log₂ 6, 139/48] and [log₂ 10, 19/5] | `lim_six`, `lim_ten` | ✅ (Fekete via Mathlib `Subadditive`). **The earlier PDF overstated this before it was formalized**; corrected |
| Proposition 4.1/4.2 (certificates) | `cert3_spec`, `cert5_spec`, `cert3_48_spec`, `cert5_30_spec` (`decide`) | ✅, also checked by an independent Python evaluator |
| Theorem 2.2(2) (Zhang Cor 4) | not formalized; **not used** by the final proofs | disclosed |
| §5 computations | not formal | labelled "evidence only"; not used in any proof |

## 4. Issues found during this audit, and fixes
1. **Overstatement in the manuscript (fixed).** The compiled PDF said "Theorem 1.4 is verified unconditionally" before the limit statements were formalized. Fixed in two ways: the limits are now formalized (`Limits.lean`), and the text was rewritten.
2. **The manuscript described Theorem A as conditional on Cor 4 (updated).** The dependence was removed in `b3c3baf` (a mod-4 argument plus 11 generated lemmas).
3. **Earlier transcriptions came from a summarizer (resolved).** They have been re-checked against the actual PDFs (§1). No discrepancy was found in any statement we rely on.
4. **Memory (disclosed).**
   - Three Lean files that import real analysis reach 2.2 GB RSS. Their private footprint is ≤ 0.32 GB; the RSS is dominated by mapped library files.
   - An earlier full build reached 2.15 GB RSS. Imports were slimmed, and it is now 1.71 GB.

## 5. Residual risks (not eliminable by self-audit)
- **Novelty:** absence of evidence only; see `research/novelty/NOVELTY_REPORT.md`. Zhang or others may know these facts.
- **Interpretation:** the notation ‖·‖₂ is also used by Campbell (2024) for a different function. The manuscript disambiguates, and our results concern Zhang's function only.
- **Lean/Mathlib soundness:** this is the standard trusted base (the kernel plus three axioms).
- **Significance:** a modest result. It extends and refutes statements from a single 2024 paper, using a classical mechanism (‖5^6‖ = 29).

## 6. How an independent reviewer can check everything
- **Hand check:** the four certificates in Propositions 4.1–4.2 need only integer arithmetic.
- **Formal check:** `scripts/verify_lean_package.sh`. It needs elan; it was verified in a fresh clone on 2026-11-30.
- **Proof of Theorem A:** read §3 of the manuscript together with Table 1. Each table cell is regenerated by `verification/check_ax_ic_0004.py`.
