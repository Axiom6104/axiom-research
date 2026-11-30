# STATE: Axiom working memory

**Last updated:** 2026-11-30 (end of session 2).
**Read this file after `CLAUDE.md` at the start of every session.**

## Current research objective
**Active direction: RD-6, 2-complexity (Zhang 2024).** This session produced:
- **AX-IC-0004** (informally proved, pending review): ‖2^m 6^r‖₂ = m+3r for r ≤ 9 and ‖2^m 10^r‖₂ = m+4r for r ≤ 5, for all m. This settles Zhang's open cases r = 8, 9 and r = 5.
- **AX-IC-0005** (rigorous, by certificate): Zhang's Conjecture 2 is **false** for every r ≥ 16 (6^r) and every r ≥ 10 (10^r). Also lim ‖6^r‖₂/r ≤ 47/16.

The anchor conjecture C(2ⁿ) = 2n is kept but **not active**. RD-1 was assessed as poor value (FA-3).

## Milestones
| Milestone | Status |
|---|---|
| M0 | ✅ |
| M1 (literature) | ✅ for the active direction. Key full texts read: Altman 2018, Altman–Zelinsky, Zhang 2024 statements, parts of He and Zelinsky |
| M2 (baseline) | ✅ (C(n) for n ≤ 10⁸; ‖·‖_ℓ engine validated) |
| M3 (formal definitions) | ✅ (Lean: Expr, C, PO-1 formally verified) |
| M4 (research gap) | ✅ (Zhang's open cases and Conj. 2) |
| M5 (precise conjecture) | ✅ (AX-IC-0004, -0006) |
| M6 (falsification) | ✅ (it disproved Conj. 2 and fixed the theorem's boundary) |
| M7 (analytical proof) | ✅ for AX-IC-0004 (informal; depends on Zhang Thm 1) |
| M8 (formal proof) | ✅ for PO-1 only; ⬜ for AX-IC-0004 |
| M9 (independent review) | ⬜ **needed** |
| M10 (manuscript) | ⬜ |

## Active hypotheses / registry
- **AX-IC-0004:** informally proved, pending review.
- **AX-IC-0005:** Disproved (Zhang Conj. 2).
- **AX-IC-0006:** open; the least failing r lies in [10, 16] for 6^r and in [6, 10] for 10^r.
- **AX-IC-0001/0002:** previously established for a ≤ 48; inactive.
- **AX-IC-0003:** low priority.

## Pending proof obligations
- **PO-2:** formalize the recurrence for C (Lean). Low priority.
- **PO-3:** Lean formalization of AX-IC-0004, with Zhang Thm 1 ("level ≤ 2 ⇒ weight ≤ 4", "level 1 ⇒ weight ≤ 2") as explicit hypotheses. A possible alternative is to import atlas-lean's formal Prop 3/Cor 3; check its license and toolchain compatibility first.
- **PO-4:** read Zhang's *proofs* of Props 3–4, to confirm that the statements we depend on are exactly as used (including the M ≥ 3 condition and forms with coinciding exponents).

## Computational findings
- `results/2026-11-30-baseline-validation.md`: C(n) for n ≤ 10⁸.
- `results/2026-11-30-two-complexity.md`: ‖·‖₂ for n ≤ 2·10⁸ (7 s, 200 MB). Conj. 2 data, Q4 data (740 cases, no deviation), and the level-3 census (7664 odd parts).
- `results/AX-IC-0005-certificates.json`: explicit counterexample expressions.

## Failed approaches / obstacles
- **FA-1:** PDFs can't be read; use ar5iv HTML.
- **FA-2:** brute-force extension of 2ⁿ checks.
- **FA-3:** extending Altman's a ≤ 48 (cost doubles per step).
- **FA-4:**
  - the L_p induction stops at level 3;
  - L₇ fails;
  - weight alone does not characterize level 3.

## Environment
- **Lean:** Lean 4.36.0 plus Mathlib v4.36.0 in `proofs/lean` (7.3 GB `.lake`, gitignored).
  - Build: `cd proofs/lean && lake build` (about 1.5 GB RSS).
  - Audit: `lake env lean Verify.lean`.
- **Disk:** about 21 GB free after installation. The supervisor's floor is 15 GB.
- **No LaTeX or poppler.**
- **Push** to origin/main is authorized for reviewed, non-sensitive progress. Force-pushes are prohibited.

## Key file locations
- **Proofs:**
  - `proofs/informal/AX-IC-0004_0005_two_complexity.md` (main write-up, with self-review §5);
  - `proofs/informal/PO-1_max_value_selfridge.md`;
  - `proofs/informal/recurrence.md`.
- **Lean:** `proofs/lean/AxiomIC/{Basic,MaxValue}.lean`.
- **2-complexity code:**
  - `experiments/python/lcomplexity.py`, `experiments/cpp/lcomplexity.cpp`;
  - `experiments/python/{zhang_conj2,level_explore,certificates}.py`;
  - `verification/{check_ax_ic_0004,verify_certificates}.py`.
- **Pipeline:** `scripts/run_validation.sh` runs everything, including the Lean build (set `SKIP_LEAN=1` to skip it).

## Unresolved questions
1. AX-IC-0006 / OP-8: what is the least r?
2. OP-9: what does level 3 look like in 2-complexity?
3. Zhang Q2 and Q4: do the same cyclotomic certificates refute them? Q4 shows no deviation up to 2·10⁸.
4. Does the published INTEGERS version of Zhang differ from arXiv v1?

## Recommended next actions
1. **Supervisor decision:** independent review of AX-IC-0004/0005. The packet is `proofs/informal/AX-IC-0004_0005_two_complexity.md`, plus `verification/`. Possibly also notify the author or the atlas-lean maintainers, but **Axiom does not contact anyone without approval.**
2. RD-6d: a cheap certificate search on Zhang Q2 and Q4 (structured 2 + 2(N−1) constructions for large exponents).
3. PO-4, then PO-3 (Lean formalization of AX-IC-0004).
4. RD-6b: a structured upper-bound search for 6^r, r = 10..15, and 10^r, r = 6..9.
