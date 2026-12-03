# DISCOVERY REPORT: strongest potentially original results

This file is maintained by Axiom. Each entry carries its exact verification status.
**Self-review and AI review are not independent expert review.**

Last updated: 2026-11-30 (session 4).

---

## D1: Zhang's Conjecture 2 is false (AX-IC-0005)

**Statement.** For all m ≥ 0:
- ‖2^m·6^r‖₂ ≤ m + 3r − 1 for every r ≥ 16;
- ‖2^m·10^r‖₂ ≤ m + 4r − 1 for every r ≥ 10.

**Asymptotic bounds (strengthened):** lim ‖6^r‖₂/r ≤ 139/48 ≈ 2.8958 and lim ‖10^r‖₂/r ≤ 19/5. Certificates for 2·3^48 (92 twos) and 2·5^30 (85 twos) were found by a heuristic search and verified independently and in Lean (`AxiomIC/Two/Asymptotic.lean`). Earlier bounds were 47/16 and 39/10.

**Witnesses** (hand-checkable):
- 2·3^16 = 2 + 2^5·(2 + 2^3(2 + 2^3))·(2 + 2^2(2 + 2^2(2 + 2^11))), using 32 twos;
- 2^4·5^10 = 2^3·(2 + 2·(2+2^2)·(2 + 2^3(2+2^7))·(2 + 2(2+2^2)(2+2^7))), using 33 twos.

**Verification status:**

| Check | Status |
|---|---|
| Explicit certificate, independent evaluator (`verification/verify_certificates.py`) | ✅ |
| **Lean 4 / Mathlib, unconditional** (`zhang_conj2_six_false`, `zhang_conj2_ten_false`, `C2_two_pow_mul_six_pow_le`; limits `lim_six`, `lim_ten` via Fekete) | ✅ standard axioms only |
| Reproducible package (`proofs/lean/PACKAGE.md`, `scripts/verify_lean_package.sh`), verified in a fresh clone | ✅ |
| Adversarial self-audit against Zhang's published PDF (`research/audit/ADVERSARIAL_AUDIT.md`) | ✅ (not independent review) |
| Human expert review | ⬜ |

**Novelty:** not found in any source reviewed (`research/novelty/NOVELTY_REPORT.md`).
- Zero citing works of Zhang (OpenAlex, Semantic Scholar).
- atlas-lean formalizes only Zhang's stated bounds.
- **The mechanism is classical** (cf. ‖5^6‖ = 29 in integer complexity); the application is what appears new.

**Significance:** modest. It refutes a recent published conjecture, which the author himself flagged as uncertain.

## D1b: Zhang's Questions 2(2) (for ℓ = 2) and 4 answered negatively (corollary of D1)
- **Q2(2), ℓ = 2:** ‖6^r‖₂ = 3r fails at r = 16. Zhang himself notes this case coincides with Conj. 2.
- **Q4** (‖2^m(2^u+2)^r‖₂ = m+(u+1)r ∀ u ≥ 2): fails for u = 2, 3, 4. The new instance is u = 4: ‖18^8‖₂ ≤ 39 < 40, since 18^8 = 2^7·(2·3^16).
- **Lean:** `zhang_q2_2_l2_false`, `zhang_q4_false` (unconditional, standard axioms).
- **Significance:** immediate corollaries, *not* independent discoveries. The earlier session-2 note "Q4: no deviation in 740 cases" covered only small r and is superseded.

## D1c: Zhang's Question 3, answered positively for every ℓ > 1 (elementary; session 5)
- **Statement:** every n ∈ ℓℤ⁺ has some ℓ^{m₀}n ∈ A_ℓ.
- **Proof:** d_m = ‖ℓ^m n‖_ℓ − m is a non-increasing sequence of naturals, so it stabilizes.
- **Lean:** `AxiomIC.Ell.zhang_q3` for general ℓ-complexity; also `CL_two_eq_C2`. Standard axioms only.
- **Significance:** low. The argument is elementary, and an informal version exists (trureturing #19862, unreviewed). The value is the formal verification.

## D2: Exact values in Zhang's open cases (AX-IC-0004)

**Statement.** For all m ≥ 0:
- ‖2^m·6^r‖₂ = m + 3r for r ≤ 9 (new: r = 8, 9);
- ‖2^m·10^r‖₂ = m + 4r for r ≤ 5 (new: r = 5).

**Proof:** an induction over the factorization structure, plus a sum-case analysis. It uses Zhang's Corollaries 2 and 4 (weight ≥ 3 ⇒ ‖n‖₂ ≥ log₂ n + 1; weight ≥ 5 ⇒ ‖n‖₂ ≥ log₂ n + 2).

**Verification status:**

| Check | Status |
|---|---|
| Informal proof (`proofs/informal/AX-IC-0004_0005_two_complexity.md`; manuscript §3) | ✅ self-reviewed |
| Finite case table, exact (`verification/check_ax_ic_0004.py`) | ✅ |
| **Lean 4, UNCONDITIONAL** (`C2_two_pow_mul_six_pow_eq`, `C2_two_pow_mul_ten_pow_eq`, no hypotheses). Zhang's Cor 2 was re-proved (also in its literal form, `zhang_cor2_literal`); Zhang's Cor 4 is **bypassed**, via a mod-4 argument plus 11 Lean-checked specific bounds | ✅ standard axioms only |
| Hypotheses checked numerically, exactly as formalized, for all even n ≤ 2·10⁹ (`verification/check_zhang_hypotheses.py`) | ✅ 0 violations (not a proof) |
| A standalone Lean proof of Zhang's Cor 4 | ⬜ not done and no longer needed; it would require Zhang's level-2 classification (Prop 4) |
| Human expert review | ⬜ |

**Novelty:** as for D1.

## D2b: Extension to r ≤ 12 (6^r) and r ≤ 7 (10^r), now UNCONDITIONAL (session 5)
- **Update:** Zhang's Corollary 4 is now **formally proved from scratch**, via his level-2 classification (`Level2Forms/Hard/Class.lean`, `zhangCor4_holds`).
  - Hence `C2_two_pow_mul_six_pow_eq_r12` and `C2_two_pow_mul_ten_pow_eq_r7` hold with no hypotheses; standard axioms only.
  - **The first-failure brackets [13, 16] / [8, 10] are now unconditional.**
- **History:** the result was first obtained conditionally (below).
- **Statement:** assuming Zhang Cor 4 (published), ‖2^m 6^r‖₂ = m+3r for r ≤ 12 and ‖2^m 10^r‖₂ = m+4r for r ≤ 7, for all m.
- **New ingredient:** the Λ = 3 case is handled by a mod-4 sum split, Cor 4, Cor 2 and a bit-disjointness weight bound. At s = 1, five specific numbers with 21 auxiliaries are handled by generated Lean lemmas.
- **Lean:** `C2_two_pow_mul_six_pow_eq_ext`, `…ten…_ext`. The hypothesis is `ZhangCor4` (explicit); standard axioms only.
- **Checker:** `verification/check_ax_ic_0006_ext.py`.
- **Limit of the method:** Λ = 4 at r = 13 / r = 8 involves product splits with unknown factorizations.

## D3: Location of the first failure (partial, computational)

- **Bracket:** the least failing exponent lies in **[13, 16] for 6^r and [8, 10] for 10^r** (D2b, D1; unconditional and formally verified).
- **Data** (exact, to 2·10⁹): no deficit for r ≤ 15 (6^r) or r ≤ 9 (10^r) at the accessible m. This is **evidence only**.

## J: Level-3 classification, computer-assisted proof (2026-12-02)
- **Result:** every even n of level ≤ 3 is 2^j times an instance of one of 19 explicit shapes. This is the level-3 analogue of Zhang's Theorem 1.
- **Consequences:**
  - wt ≥ 9 ⇒ level ≥ 4, independent of Thurber 1973.
  - Hence, *computer-assisted*, ‖2^m 6^r‖₂ = m + 3r for r ≤ 14 and ‖2^m 10^r‖₂ = m + 4r for r ≤ 8. This combines the Lean theorems with hypothesis T3 and this proof of T3.
- **Status:** not formalized; self-reviewed only, so independent review is needed. A soundness bug (missing δ ≤ 0 check) was found in self-review and fixed before the final run. A second, sympy-free arithmetic core reproduces the result exactly.

## I: Improved asymptotic bound for 6^r (2026-12-01)
- **Result:** ‖2·3^48‖₂ ≤ 91 (previously 92), so lim ‖6^r‖₂/r ≤ 23/8 = 2.875 (previously 139/48 ≈ 2.896). Unconditional.
- **Verification:** formally verified (`lim_six_23_8`); the certificate passes the independent evaluator.
- **Manuscript:** updated (Theorem 1.4 bound, Proposition 4.3).

## H: Exact values extended, conditional on Thurber 1973 (2026-12-01)
- **Result:** assuming Thurber's theorem, transferred to 2-complexity via ℓ ≤ ‖n‖₂:
  - ‖2^m 6^r‖₂ = m + 3r for r ≤ 14;
  - ‖2^m 10^r‖₂ = m + 4r for r ≤ 8;
  - the first failure of Zhang's Conjecture 2 is bracketed in [15, 16] and [9, 10].
- **Status:** **formally verified, conditional on Thurber's theorem as an explicit Lean hypothesis** (`ThurberThm`). Theorems: `C2_two_pow_mul_six_pow_eq_r14`, `C2_two_pow_mul_ten_pow_eq_r8`. See `results/2026-12-01-ax-ic-0006-thurber-conditional.md`. Manuscript Remark 7.2 added.

## G: Addition-chain connection (2026-12-01)
- **Bound:** ℓ(n) ≤ ‖n‖₂ is formally verified (`chainLen_le_C2`). It is elementary and not claimed as new.
- **Consequences:**
  - Zhang's Corollaries 2 and 4 follow from the classical chain results reported in Thurber 1973.
  - Thurber's m = 3 theorem gives AX-IC-0008 at level 3.
  - Our conjecture AX-IC-0008 is implied by Thurber's conjecture, so it is **not original**.
- **Manuscript:** Remark 2.3 added.

## F: Formalization of Zhang's main theorem (session 5)
- **Update:** Zhang's Theorem 1 is formally verified in full, both parts and both directions, with literal statements: `zhang_thm1_1`, `zhang_thm1_2`.

### Earlier note: the level-2 classification
- **What:** an independent Lean proof that second-band values (k twos, 2^(k−2) < v ≤ 2^(k−1)) are exactly Zhang's level-≤2 forms. This is the "only if" direction of his Theorem 1(2), and it implies Cor 4. Cor 2 was also re-proved.
- **Novelty:** formalization only. atlas-lean has an independent formalization of Cor 4, which was not used (licence unasserted).

## Not discoveries (recorded for honesty)
- **PO-1** (Selfridge bound) was formalized in Lean. It is classical; the contribution is formalization only.
- **L_p(r) for p = 7** fails at r = 2. This is a routine analogue of ‖5^6‖ < 30.
