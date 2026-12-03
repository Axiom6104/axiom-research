# STATE: Axiom working memory

**Last updated:** 2026-11-30 (session 5).
**Read this file after `CLAUDE.md` at the start of every session.**

## Status of the main results (details in `DISCOVERY_REPORT.md`)
| ID | Result | Formal status |
|---|---|---|
| AX-IC-0004 | ‖2^m 6^r‖₂ = m+3r (r ≤ 9), ‖2^m 10^r‖₂ = m+4r (r ≤ 5), all m | ✅ Lean, **unconditional** (`C2_two_pow_mul_six_pow_eq`, `…ten…`) |
| AX-IC-0005 | Zhang's Conj. 2 false for r ≥ 16 / r ≥ 10, all m; λ₆ ≤ 139/48, λ₁₀ ≤ 19/5 (limits exist) | ✅ Lean, unconditional (`zhang_conj2_*_false`, `lim_six`, `lim_ten`) |
| (corollary) | Zhang Q2(2) for ℓ = 2 and Q4 (u = 2, 3, 4; e.g. ‖18^8‖₂ ≤ 39 < 40) answered negatively | ✅ Lean (`zhang_q2_2_l2_false`, `zhang_q4_false`) |
| AX-IC-0006 | least failing exponent ∈ **[13, 16] (6^r) / [8, 10] (10^r)** | partial; ✅ Lean, **unconditional** (Zhang Cor 4 proved: `zhangCor4_holds`) |
| AX-IC-0007 | λ₆ ∈ [log₂ 6, 139/48], λ₁₀ ∈ [log₂ 10, 19/5] | open |

- **Audit:** `proofs/lean/Audit.lean` must reproduce `audit.expected` byte-for-byte.
- **Verification:** `scripts/verify_lean_package.sh` does this. It passed in a fresh clone on 2026-11-30.
- **Self-audit:** `research/audit/ADVERSARIAL_AUDIT.md` checked every statement against the published PDF (SHA-256 recorded there). **Not independent review.**

## Manuscript
- **Source:** `papers/2complexity/main.tex`. Compiled with Tectonic 0.17.0 (`tectonic -X compile main.tex`) to `main.pdf` (6 pages). All pages were visually reviewed.
- **Rendering pages for review:** `swift scripts/pdf_to_png.swift FILE.pdf OUTDIR 1.6` (macOS PDFKit).
- **Author list and AI-disclosure paragraph:** placeholders, for the supervisor to complete.
- **Not submitted.** Correspondence drafts are in `papers/correspondence/`. **NOT SENT.**

## Open obligations / items
- **A standalone formalization of Zhang's Cor 4.** It needs his level-2 classification (Prop 4). It is not needed for our results, and was not done.
  - *Why weight alone fails:* an inductive invariant of only "weight ≤ 4" breaks in the product case. Example: 1.10101₂ × 3 has weight 6. The full form list (a)–(d) is required.
- **Memory.** Lean files importing real analysis (`Limits`, `Faithfulness`, `Audit`) reach 2.2 GB RSS, with private footprint ≤ 0.32 GB. This nominally exceeds the 2 GB budget; it is documented in `PACKAGE.md`.
- **AX-IC-0006 bounded search** (session 4): see the RESEARCH_LOG and the results file for the outcome.

## Environment
- **Lean:** Lean 4.36.0 + Mathlib v4.36.0 (`proofs/lean`; `.lake` 7.3 GB, gitignored). Tectonic 0.17.0 (Homebrew).
- **Disk:** about 17 GB free. The floor is 15 GB, so avoid any new multi-GB downloads.
- **Exact ‖·‖₂ table to 2·10⁹:** regenerate with `build/lcomplexity 2 1000000000 FILE` (2 min, 1 GB). Delete it after use.

## Session 5 notes
- **DONE:** Zhang Cor 4 was formalized via the level-2 classification (`AxiomIC/Two/Level2*.lean`), so the extension is unconditional.
- **Next frontier for AX-IC-0006:** a level-3 classification (it would extend the induction to Λ = 4, i.e. r = 13 for 6^r and r = 8 for 10^r).
- **Q4 for u ≥ 5:** no counterexample found. A uniform disproof is not available (see the RESEARCH_LOG).

## Latest (2026-12-02, l)
- **Independent sympy-free core:** reproduces the level-3 closure check exactly.
- **New goal:** settle r = 15 (6^r) and r = 9 (10^r), i.e. the exact least failing exponents. Reduced to **T4** (wt ≥ 17 ⇒ level ≥ 5) plus finite checks. See `results/2026-12-02-level4-plan.md`.
- **Level-4 data:** 57 shapes, saturated by n = 2.4·10⁶.
- **Adaptive regions:** at level 4, 26,380 valid regions (25 s), and every valid level-4 instance has wt ≤ 16 (exact). So completeness of the 57 shapes ⇒ T4.
- **Closure now estimated at hours, not days.** The remaining design problem is the matcher (global lookups infeasible); see the plan for options (a) and (b).

## Latest (2026-12-02, k)
- **AX-IC-0010 has a computer-assisted proof** (run 3, 0 failures; `proofs/informal/level3_classification.md`).
  - Gives T3 without Thurber, and so the 6^r (r ≤ 14) and 10^r (r ≤ 8) exact values computer-assisted (via the Lean hypothesis ThurberT3).
- **Next:**
  1. An independent re-check, e.g. a second implementation or a different lookup method.
  2. Formalize via a generator: case lemmas, with Lean checking polynomial identities by `ring` and inequalities by `omega`/`norm_num`.
  3. Update the manuscript only after review.

## Latest (2026-12-01, j)
- **Rigorous (computer-assisted, exact arithmetic):** shape validity patterns are exact for all exponents, and every valid shape value has wt ≤ 8. So AX-IC-0010 ⇒ T3 ⇒ the 6^r (r ≤ 14) and 10^r (r ≤ 8) values become unconditional.
- **Remaining gap:** completeness of the shape list (the induction step with unbounded parameters).
  - Scope measured for level-1 products: 5,710 symbolic regions need rewrites, and 12,574 finite points need numeric lookup.
  - Next: a normalizer (absorb e = 1 degeneracies), then polynomial matching. See the end of `results/2026-12-01-level3-data.md`.

## Latest (2026-12-01, i)
- **Closure check:** AX-IC-0010 is closed under the induction step on bounded parameters (0 failures in 128k combinations; the mutation test is sensitive).
- **Validation:** the level-2 shapes reproduce Zhang's forms exactly.
- **Remaining:** turn the closure check into a proof. The parameters must be unbounded, with "≥ T" patterns handled by inequality reasoning; then generate Lean.

## Latest (2026-12-01, h)
- **Carry crux data:**
  - (2,2) carry products have weight ≤ 8.
  - (1,3) carry products exist only for y ≤ 7, and all have weight ≤ 8.
- **New conjecture AX-IC-0011:** at level L, max mantissa = 2 − 2^(1−2^L), extremal 2^j(2^(2^L)−1); verified for L ≤ 4. See `results/2026-12-01-max-mantissa.md`.
- **Done:** AX-IC-0011 for L ≤ 2 (Lean). The shapes are consistent with L = 3 (max mantissa exactly 255/128). **Next:** the AX-IC-0010 proof via a generator; the plan is in `proofs/informal/level3_plan.md`.

## Latest (2026-12-01, g)
- **AX-IC-0010 registered:** level 3 has 15 expression shapes. The list saturates by n = 36,720, with nothing new to 2·10⁹. Script: `experiments/python/level3_shapes.py`.
- **Exponent analysis done:** 5 free shapes and 10 carry shapes (finite pattern unions); max weight 8 everywhere.
- **Next:** prove T3 directly, or AX-IC-0010.
  - The crux is identified: product cases with a carry. The (2,2) case is finite. The (1,3) case needs y-splitting, since level-3 numbers with mantissa > 4/3 are numerous (1,682 odd parts).
  - Framework: adapt Altman–Zelinsky's bounded-defect method (Thm 4.4) and Altman 2018's low-defect polynomials to base 2.
  - Estimated as a large, multi-session project. The best plan is a Lean generator in the style of SpecificBounds.

## Latest (2026-12-01, f)
- **OP-9 (level-3 classification):**
  - Data are in `results/2026-12-01-level3-data.md`: 10,395 odd parts, weights 4–8.
  - The triple product (2^a+1)(2^b+1)(2^c+1) covers only 369 of the 624 weight-8 odd parts.
  - Next: an automated family enumeration (lifting).
- **Search:** ymax = 4 at depths 4 and 5 confirms 91 for 2·3^48.
- **Incident:** a memory overrun of 2.93 GB (FA-8).

## Latest (2026-12-01, e)
- **lim ‖6^r‖₂/r ≤ 23/8:** new depth-3 certificate ‖2·3^48‖₂ ≤ 91, formal `lim_six_23_8`. Audit: 24 theorems.
- **Search frontier:**
  - Depth 3 for 10^r: no gain (ratio 3.8 at best).
  - 2·3^72 at depth 3: exceeded the 80-minute time box; inconclusive.
  - Idea: a dedicated cyclotomic search. Build 2·3^r = 2 + 2∏Φ_d(3), recursively choosing groupings of the Φ_d(3) into even factors; it is cheaper than a generic search.

## Latest (2026-12-01, d)
- **Formalized:** exact values 6^r for r ≤ 14 and 10^r for r ≤ 8, conditional on `ThurberThm` (Thurber 1973, literal statement). Audit: 23 theorems.
- **Next options:**
  - (a) Formalize Thurber's m = 3 proof. It is long (14 pages of case analysis) and probably too costly.
  - (b) Push to Λ = 5. This needs m = 4 of Stolarsky's conjecture (open) or level-4 structure.
  - (c) Read Altman's dissertation section on addition chains.
  - (d) Look for whether a 2-complexity-specific argument can prove T3 directly. Formula chains are special, so this may be easier than Thurber's general result.

## Latest (2026-12-01, c)
- Conditional on Thurber 1973 (read in full): exact values extend to 6^r for r ≤ 14 and 10^r for r ≤ 8. The brackets become [15, 16] and [9, 10]. Computer-assisted, not formalized.
- **Next:** formalize this, with T3 as a hypothesis (`ThurberT3 : ∀ n, 2 ∣ n → 9 ≤ wt n → 8 * n ≤ 2 ^ C2 n`), by extending the generators gen_lean_sumcases.py and gen_lean_specific_bounds.py. This mirrors the ZhangCor4 route.
- **Attribution correction:** Thurber's conjecture is Stolarsky's (1969). The cases m ≤ 2 are in Knuth, TAOCP vol. 2 (1969), Theorem C.

## Latest (2026-12-01, b)
- AX-IC-0008 is the 2-complexity form of Thurber's 1973 conjecture (via ℓ ≤ ‖n‖₂). It is not original, and its level ≤ 3 cases follow from known chain results.
- Manuscript Remark 2.3 records this.
- **Next options:**
  - (i) Read Thurber 1973 in full (open access on msp.org) to confirm the m ≤ 2 attributions.
  - (ii) Search the literature for ℓ(n) ≤ ‖n‖ in integer-complexity papers.
  - (iii) Return to the open exact values 6^13 and 10^8 (OP-9), which need a level-3 classification.

## Latest (2026-12-01)
- **AX-IC-0008:** 0 violations for even n ≤ 2·10⁹. Use the in-memory engine check; no table is written to disk.
- **AX-IC-0009:** ℓ(n) ≤ ‖n‖₂, formally verified. With Schönhage [SEC], AX-IC-0008 holds up to a factor of 4.38.
- **Disk:** 13 GB free on 2026-12-01, still below the 15 GB threshold for heavy jobs.
- **Next:**
  1. Read Schönhage's 1975 paper, or a reliable secondary source, at full text. Upgrade [SEC] and check whether his method adapts to formulas without the constant.
  2. Possibly formalize Corollary B with Schönhage's bound as an explicit hypothesis.

## BLOCKER (earlier)
- **When disk is low,** run the verification with `SKIP_CACHE_GET=1 scripts/verify_lean_package.sh`. Otherwise `lake exe cache get` re-downloads about 0.5 GB to ~/.cache/mathlib; this happened once and was removed again.
- **Latest:** Zhang's Theorem 1 is fully formalized (`zhang_thm1_1`, `zhang_thm1_2`); commit `bdcc844`.
- **The disk is nearly full** (about 0.84 GB free). The causes are outside the project: a staged macOS update and user caches. Do not run builds or tables until there is at least 15 GB free.
- **Pending experiment:** test "wt(n) ≤ 2^level(n)" on the exact table to 2·10⁹ (needs about 1 GB of disk for the table).

## Recommended next actions
1. **Supervisor:**
   - fill in the authors and the disclosure;
   - decide on the review route (the letters are drafted);
   - optionally publish the Lean package.
2. *(Optional, large)* a standalone formalization of Zhang's Prop 4 / Cor 4.
3. **AX-IC-0006/0007:** smarter search (cyclotomic-structured constructions) or a level-3 theory. Prioritize rigor.
4. Zhang Q2/Q4/Q5 (cheap falsification).

## In progress: formal proof of Zhang's Cor 4 (PO-5), started at the end of session 5
- **Data** (exact brute-force value sets, expressions with exactly k twos, k ≤ 20):
  - Second-band values (2^(k−2) < v ≤ 2^(k−1)) always have binary weight ≤ 4, consistent with Zhang.
  - The band sizes are 1, 4, 7, 12, 18, 27, 37, 49, 63, 78, 94, 112, 131, 152, 174, 198, 223 for k = 4..20.
- **Plan:** a structural induction like `top_band`, whose invariant is the explicit list of level-1 forms plus Zhang's (a)–(d) at m = k−2.
  - *The hard case:* a top-band non-power factor 2^α(2^t+1) times a second-band value.
  - *Payoff:* the r ≤ 12 / r ≤ 7 extension becomes unconditional.
- **Not started in Lean.**
