# Research log

Chronological. Newest entries last.

## 2026-11-30: Session 1, initialization

**Repository and environment**
- The configured working directory `axiom-research-mac/axiom-research` did not exist. The actual git repo is `axiom-research-mac/` (origin `Axiom6104/axiom-research`, one commit `db8f976`, containing a README, a .gitignore and a `.venv`). All existing work was preserved.
- Toolchain:

  | Component | Status |
  |---|---|
  | Hardware | Apple M1, 8 GB RAM, macOS 14.6.1, 31 GB disk free |
  | Python | 3.15.2 venv (numpy, sympy, gmpy2, z3, pytest, …) |
  | C++ | Apple clang 16, cmake |
  | gh | authenticated |
  | Lean | elan present, **no toolchain** |
  | Mathlib, LaTeX, poppler | absent |

- Running `lean --version` triggered elan's auto-download of Lean 4.36.0. **Axiom stopped it** because the install had not been approved. The partial files remain in `~/.elan` (see STATE.md).

**Literature (first pass)**
- Sources: arXiv listings, ar5iv full text of Altman–Zelinsky 2012, the arXiv HTML of He 2023, the OEIS. Details are in `research/literature/README.md`.
- C(2ⁿ) = 2n is open. The 3-smooth form is proved for a ≤ 48 (Altman 2018) and checked by computer to 2^126 (He 2023).
- No formalization of integer complexity was found.

**Computation**
- Wrote the reference recurrence, the pruned recurrence and the expression enumeration in Python, plus a C++ engine.
- Validated to n ≤ 10⁸ against OEIS A005245, A005520 and A000792, and against Altman–Zelinsky Thm 1.6 (368 numbers with δ < 1; exact match).
- Mutation-tested the suite.
- Record: `results/2026-11-30-baseline-validation.md`.

**Analysis**
- Ranked 12 research directions (`research/roadmap.md`).
- **Recommended:** RD-1 (extend the defect-classification proof range for 2^a 3^k), with RD-2 (Lean foundations) as its companion.
- **First lemma:** PO-1 (the E(k) / Selfridge bound).
- **First question:** Q1 (what limits Altman's a ≤ 48).

**Outcome**
- Milestones M0 and M2 reached; M1 partial.
- No original results. This was expected for an initialization session.

## 2026-11-30: Session 2 (after supervisor approval)

**Environment**
- The supervisor approved the Lean and Mathlib install, the cleanup and the push.
- A complete Lean 4.36.0 toolchain had appeared in `~/.elan` at 12:50. Axiom did not install it (it may have been installed by the supervisor). Axiom kept and used it.
- Removed the stale 253 MB download archive from `~/.elan/tmp`, after confirming no process had it open. The lock file was already gone.
- Pinned Mathlib v4.36.0 and fetched its cache: 7.3 GB, leaving about 21 GB free.

**Literature**
- Altman 2018 [FT]: Thm 1.6 (a ≤ 48) is a computer-assisted proof. The k = 48 run took about 20 h, and each +1 roughly doubles the cost.
- He 2023: the search to 2^126 is described as exact.
- Hence RD-1 was downgraded (FA-3).
- Zhang 2024 [FT statements]: Thm 2 leaves r = 8, 9 (6^r) and r = 5 (10^r) open; Conj. 2 is stated.
- Related third-party work: atlas-lean (formalizing Zhang's bounds) and trureturing #19862 (Q3).

**PO-1**
- Wrote the informal proof and formalized it in Lean (Selfridge bound, E(k) maximality, C(3^m) = 3m).
- The axiom audit is clean.
- The result is classical, so this is formalization only.

**2-complexity**
- Built and validated an ℓ-complexity engine (it reproduces Zhang Thm 1 for n ≤ 2^17).
- **AX-IC-0004:** an induction over the factorization structure, plus a sum-case bound and Zhang Thm 1. It gives the exact values for r ≤ 9 (6^r) and r ≤ 5 (10^r), for all m.
- **AX-IC-0005:** the falsification pass of L_p found ‖2·3^16‖₂ = 32. Explicit certificates verified by an independent evaluator show ‖6^16‖₂ ≤ 47 and ‖10^10‖₂ ≤ 39. With submultiplicativity, **Zhang's Conjecture 2 fails for all r ≥ 16 (6^r) and all r ≥ 10 (10^r)**. The mechanism is a cyclotomic factorization of p^r − 1.

**Self-review**
- Details are in the proof document §5.
- Novelty search: nothing found in the sources reviewed.
- **Independent review is still needed.**

## 2026-11-30: Session 3 (supervisor priorities: consolidate, strengthen, originality, paper, review drafts)

**Lean**
- Formalized 2-complexity (`AxiomIC/Two/`).
- **AX-IC-0005 is formally verified, unconditionally.** The certificates are checked by `decide`, and `zhang_conj2_six_false` / `zhang_conj2_ten_false` are proved.
- **AX-IC-0004 is formally verified, conditional on Zhang's Cor 2 and Cor 4 as explicit hypotheses.** The 14 sum cases are generated as Lean proofs.
- **Zhang's Cor 2 was then proved formally from scratch** (`top_band` invariant), so AX-IC-0004 now depends only on Cor 4.
- Audit: standard axioms only; no sorry or native_decide.
- The hypotheses, exactly as formalized, were checked numerically on all even n ≤ 2·10⁹: 0 violations.

**Computation**
- Memory-reduced engine. Exact ‖·‖₂ table to 2·10⁹ (124 s, 1 GB).
- First deficits: 6^r at r = 16, 10^r at r = 10. Nothing earlier within range.
- A heuristic upper-bound search (factor plus small additive steps) found certified bounds ‖6^48‖₂ ≤ 139 and ‖10^30‖₂ ≤ 114. Hence λ₆ ≤ 139/48 and λ₁₀ ≤ 19/5 (also in Lean).

**Novelty**
- OpenAlex and Semantic Scholar show 0 citations of Zhang.
- arXiv, zbMATH, OEIS and GitHub show no prior result.
- **Prior art for the mechanism** (‖5^6‖ = 29) is acknowledged.
- Campbell 2024 uses the same notation for a different function.
- New integer-complexity literature: Konyagin–Oganesyan 2026.

**Paper and outreach**
- Manuscript drafted at `papers/2complexity/main.tex`. Not compiled: no LaTeX.
- Letters to Zhang and Altman drafted. **Not sent.**
- `DISCOVERY_REPORT.md` created.

**Errors caught by self-checking**
- Manuscript weights wt(13118) and wt(39362) were wrong, and the claim "equality for all s" was overstated (it holds only for s ≥ r).
- In the novelty report, the first difference from A056792 was misstated.
- One run went over the memory budget.

All were corrected before commit.

## 2026-11-30: Session 4 (supervisor priorities: compile, Cor 4, audit, package, rigor)

**Manuscript**
- Tectonic 0.17.0 installed via Homebrew (about 50 MB plus its TeX bundle cache).
- First, Axiom deleted 1.3 GB of its own regenerable scratch tables, to stay above the 15 GB disk floor.
- `main.pdf` compiles. All pages were reviewed visually (rendered via PDFKit).
- **Found an overstatement:** the PDF called Theorem 1.4 "verified unconditionally" although its limit statements were not formalized. Fixed by formalizing them and rewording.

**Zhang's Corollary 4**
- *Analysis:* a "weight ≤ 4" invariant alone cannot close the product case (counterexample shape: 1.10101₂ × 3), so a standalone formalization needs Zhang's full level-2 classification.
- *Instead,* the only use of Cor 4 in AX-IC-0004 was **bypassed**:
  - for s ≥ 2, x = 2^s q − 2 ≡ 2 (mod 4) forces a sum split, which is closed by Cor 2;
  - for s = 1, 11 specific lower bounds (13120, 39364, 6248, and eight auxiliary numbers) were generated as Lean proofs.
- **AX-IC-0004 is now formally verified with no hypotheses.**
- A standalone proof of Cor 4 was **not** done.

**Audit**
- Zhang's published INTEGERS PDF and the arXiv v1 PDF were downloaded (hashes recorded) and read directly.
- The definition, Theorem 2 and Conjecture 2 match our statements exactly. Cor 2 was re-proved in literal form, and `C2` satisfies Zhang's recursive definition (both in Lean).
- See `research/audit/ADVERSARIAL_AUDIT.md`.

**Package**
- `proofs/lean/PACKAGE.md`, `Audit.lean`, `audit.expected` and `scripts/verify_lean_package.sh`.
- Verified in a fresh `git clone`, with Mathlib dependencies APFS-cloned so no extra disk was used.

**Memory**
- The full build had peaked at 2.15 GB RSS. Imports were slimmed, bringing it to 1.71 GB.
- The real-analysis modules reach 2.2 GB RSS, but their private footprint is ≤ 0.32 GB. This is **documented as a nominal deviation**.
- **Reproduction:** the session-3 heuristic-search script, after the FA-5 fix, reproduces the original run exactly.
- **Bounded first-failure search** (r = 10..15 for 6^r, r = 6..9 for 10^r, m ≤ 3): no saving found. Evidence only.
- **Zhang's Questions, read from the published PDF:** Q2(2) for ℓ = 2 and Q4 (u = 2, 3, 4) have negative answers. These are immediate corollaries: the new instance is ‖18^8‖₂ ≤ 39 < 40. Formalized as `zhang_q2_2_l2_false` and `zhang_q4_false`. The session-2 note "Q4: no deviation" (small r only) is superseded.
- **Lean package:** 11 theorems audited, all with standard axioms only. The verify script passes. The full build peaked at 1.99 GB RSS, 0.16 GB private.

## 2026-11-30: Session 5 (autonomous goal: continue research)

**Zhang Q4 for u ≥ 5**
- No saving was found for P = 17, 33, 65 in the exact table, nor for P = 17 up to r = 16 by heuristic search.
- *Analysis:* for P = 2^(u−1)+1 the cyclotomic recursion gives exactly the conjectured cost. The 3^16 saving comes from the near-coincidence 3^8·10 ≈ 2^16, which makes (3²+1)(3⁸+1)/2 = 2^15+2^5+2^3+2 binary-sparse.
- *Conclusion:* a uniform disproof of Q4 for all u is not available with this mechanism. Recorded.

**AX-IC-0006, partial: extension of Theorem A**
- Assuming Zhang Cor 4: L₃(r) holds for r ≤ 12 and L₅(r) for r ≤ 7. Hence the first-failure brackets narrow to [13, 16] and [8, 10].
- *New argument for Λ = 3:* a mod-4 sum split plus Cor 4/Cor 2. At s = 1, five specific numbers with 21 auxiliaries are handled by generated Lean lemmas (Cor 4 is a hypothesis).
- *Lean:* `C2_two_pow_mul_six_pow_eq_ext` and `…ten…_ext` are formally verified, conditional on `ZhangCor4`. Standard axioms only.
- *Checker:* `verification/check_ax_ic_0006_ext.py`.
- *The method stops at Λ = 4* (r = 13 / r = 8), where product splits with unknown factorization appear.

**FA-6:** the verification script was skipping its sync check when given a relative path. Fixed so it fails closed.

**Memory**
- The lake build peaked at 2.25 GB RSS (0.17 GB private).
- The extension lemmas peaked at 1.63 GB.

**Manuscript:** Theorem 1.5 added (conditional on Cor 4), with its proof and remark. 7 pages; reviewed.
- **Cor 4 shortcut (FA-7):** it does not work for all q (fractional-part obstruction). The extension stays conditional on the published Cor 4.
- **Zhang Q3, positive answer for every ℓ > 1:** the elementary monotonicity argument is formalized as `AxiomIC.Ell.zhang_q3`. This also adds general ℓ-complexity `CL` and the consistency lemma `CL_two_eq_C2`.
- **Zhang's Corollary 4 formally proved from scratch.**
  - *Inductive invariant:* `band_invariant`. Expressions with 2^k < 4v are top-band or Zhang level-2 forms. The data showed the second-band values equal Zhang's forms exactly for k ≤ 21.
  - *Hard product case:* (`Level2Hard.lean`) handled by gap-parameter case analysis with nlinarith.
  - *Consequence:* the r ≤ 12 / r ≤ 7 extension is **unconditional**, and the first-failure brackets are [13, 16] and [8, 10].
  - *Audit:* standard axioms only. The full build peaked at 1.74 GB RSS.
- **Manuscript:** Theorem 1.5 is now unconditional. The abstract, Section 6 and the open questions were updated.
- **DISK BLOCKER (2026-11-30, late session 5):** the data volume reached 100% (237 MB free).
  - *Causes found* (read-only checks):
    - macOS update snapshots (`com.apple.os.update-…`, `MSUPrepareUpdate`) are being staged;
    - ~/Library/Caches holds 12 GB, including 3.7 GB of Homebrew cache.
  - *Axiom's own artifacts:* deleting the session-4 clone test (7.3 GB apparent) freed almost nothing; its blocks were APFS-shared, so it was not the cause. Axiom also deleted its own `~/.cache/mathlib` (457 MB). Free space is now about 0.84 GB.
  - *Code fix:* the C++ engines silently produced empty output files when the disk was full; they now check `fwrite`/`fclose`.
  - *Not run:* the "wt(n) ≤ 2^level(n)" test (level-3 data suggests it holds: max weight 2, 4, 8 at levels 1, 2, 3 for k ≤ 24).
  - **Paused, pending the supervisor freeing space.**
- **AX-IC-0008** (conjecture): wt(n) ≤ 2^level(n). 0 violations for even n ≤ 10⁸, tight at levels 1–4. Registered; a naive proof fails (see the registry).
- **Zhang's Theorem 1 formally verified in full** (both parts, both directions, literal statement; `zhang_thm1_1`, `zhang_thm1_2`). Audit: 20 theorems, standard axioms only.
- 2026-12-01: AX-IC-0008 checked in memory (no disk) for all even n ≤ 2·10⁹: 0 violations, tight at levels 1–4. 135 s, 1.0 GB RSS.
- 2026-12-01: **AX-IC-0009** ℓ(n) ≤ ‖n‖₂, formally verified (`chainLen_le_C2`). With Schönhage [SEC] this gives wt(n) < 2^(level+2.13), so AX-IC-0008 holds up to a factor of 4.38. AX-IC-0008 follows from the constant-free chain conjecture. Audit: 21 theorems.
- 2026-12-01: Literature: Thurber 1973 [ABS]: ν ≥ 2^m+1 ⇒ ℓ ≥ λ+m+1, proved for m ≤ 3. With ℓ ≤ ‖n‖₂, AX-IC-0008 is implied by Thurber's conjecture (not original), and Zhang's Cor 2/4 follow from classical chain results. Manuscript Remark 2.3 added; recompiled.
- 2026-12-01: Read Thurber 1973 in full. Conditional on its theorem (T3), new checker check_ax_ic_0006_thurber.py extends exact values to 6^r for r ≤ 14 and 10^r for r ≤ 8. Cross-checked against 45 exact table values. Brackets [15,16] / [9,10], conditional.
- 2026-12-01: Formalized the Thurber-conditional extension. ThurberTools.lean (ThurberThm hypothesis, thurberT3_of_thm, close3, close4_s2) plus generated SpecificBoundsT and SumCasesT, and Thm2ExtT: ‖2^m6^r‖₂ = m+3r (r ≤ 14), ‖2^m10^r‖₂ = m+4r (r ≤ 8), given ThurberThm. Package verified; audit 23 theorems; manuscript Remark 7.2.
- 2026-12-01: Depth-3 heuristic search: ‖2·3^48‖₂ ≤ 91, so lim ‖6^r‖₂/r ≤ 23/8 = 2.875 (was 139/48). Certificate verified by the evaluator and by Lean (Asymptotic2.lean, lim_six_23_8). Manuscript updated. r = 56 gives no improvement (ratio 2.946).
- 2026-12-01: Level-3 data: 10,395 odd parts (weights 4–8). The triple-product form covers 369/624 at weight 8, so a classification needs many families. Memory overrun of 2.93 GB in the scan (FA-8, fixed by smaller chunks).
- 2026-12-01: AX-IC-0010: level-3 optimal expressions fall into 15 shapes (saturated by n = 36,720; none new to 2·10⁹).
- 2026-12-01: AX-IC-0010 exponent analysis: 5 free shapes and 10 carry shapes (validity determined by truncated exponents); max weight 8 over all valid tuples. So AX-IC-0010 would give T3 unconditionally.
- 2026-12-01: Direct T3 proof analysis: sums and carry-free products are easy; the crux is carry products (2,2) and (1,3). 1,682 level-3 odd parts have mantissa > 4/3, so there is no small top form. Plan: adapt Altman–Zelinsky bounded-defect machinery to base 2.
- 2026-12-01: AX-IC-0011 (max mantissa at level L is 2 − 2^(1−2^L), extremal 2^j(2^(2^L)−1)), verified for L ≤ 4. Carry-product data: weight ≤ 8 in the (2,2) and (1,3) cases; (1,3) carries need y ≤ 7.
- 2026-12-01: AX-IC-0011 formally verified for L = 1, 2 (MantissaBound.lean). Audit: 25 theorems.
- 2026-12-01: Level-1/2 shapes reproduce Zhang's forms exactly. Bounded closure check of AX-IC-0010: 0 failures in 127,969 combinations (values to about 2^60); the mutation test is sensitive.
- 2026-12-01: Rigorous pattern analysis: validity patterns are exact for all exponents; every valid shape value has wt ≤ 8 (exact, computer-assisted). AX-IC-0010 completeness is now the only gap to unconditional T3.
- 2026-12-02: AX-IC-0010 computer-assisted proof complete (closure run 3, sound version, 0 failures); gives T3 without Thurber. Not formalized; self-reviewed.
- 2026-12-02: Independent (sympy-free) arithmetic core reproduces the level-3 closure check exactly (0 failures; mutation-tested).
- 2026-12-02: Reduced the exact least failing exponents (6^r: 15 vs 16; 10^r: 9 vs 10) to T4 (wt ≥ 17 ⇒ level ≥ 5) plus finite checks. Level-4 data: 57 shapes, saturated by 2.4·10⁶. The full level-4 pipeline is estimated at days of CPU; not started pending approval.
- 2026-12-02: Adaptive exact region refinement: level 3 needs 511 regions (vs 6,252, same results); level 4 needs 26,380 regions in 25 s, with every valid instance of weight ≤ 16 (exact). Completeness of the 57 shapes ⇒ T4.
