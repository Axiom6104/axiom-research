# STATE: Axiom working memory

**Last updated:** 2026-11-30 (end of session 3).
**Read this file after `CLAUDE.md` at the start of every session.**

## Current objective (supervisor priorities, session 3)
1. **Consolidate D1/D2** (AX-IC-0005/0004).
   - Lean: AX-IC-0005 is ✅ unconditional. AX-IC-0004 is ✅ conditional **only on Zhang Cor 4**; Cor 2 was proved formally this session.
   - **Next: formalize Cor 4 (PO-5).**
2. **Strengthen.**
   - The asymptotic bounds were improved to 139/48 and 19/5.
   - The first-failure bracket is [10, 16] / [6, 10], still open.
   - Next: a deeper search, and a level-3 theory.
3. **Originality.** `research/novelty/NOVELTY_REPORT.md` is done. Re-run it before any submission.
4. **Manuscript.** `papers/2complexity/main.tex` is drafted. **It has not been compiled, because no LaTeX is installed.**
5. **Correspondence.** Drafts for Zhang and Altman are in `papers/correspondence/`. **NOT SENT.** Explicit approval is needed.

The tracker for the strongest results is **`DISCOVERY_REPORT.md`**.

## Registry snapshot
| ID | Status |
|---|---|
| AX-IC-0004 | Formally verified, conditional on Zhang Cor 4 (hypothesis checked numerically to 2·10⁹) |
| AX-IC-0005 | Disproved Zhang Conj. 2; formally verified, unconditional |
| AX-IC-0006 | Open: least failing exponent ∈ [10, 16] (6^r) and [6, 10] (10^r) |
| AX-IC-0007 | Open: λ₆ ∈ [log₂ 6, 139/48] and λ₁₀ ∈ [log₂ 10, 19/5] |
| AX-IC-0001/2 | Inactive (anchor) |
| AX-IC-0003 | Low priority |

## Pending proof obligations
- **PO-5:** Lean proof of `ZhangCor4` (weight ≥ 5 ⇒ 4n ≤ 2^‖n‖₂).
  - *Plan:* a structural induction like `top_band`, covering the band 2^{k−2} < v ≤ 2^{k−1}. The inductive invariant must be Zhang's level-2 form list (a)–(d) together with level 1.
  - *The hard case:* a product of a level-2-band value with a level-1 non-power.
  - *Code reuse:* do NOT copy atlas-lean (licence NOASSERTION).
- **PO-4:** confirm the statements of Zhang's Cor 2 and Cor 4 against the *published* INTEGERS PDF. The PDF is not machine-readable here.
- **PO-2:** Lean recurrence for integer complexity C. Low priority.

## Key results and files
- **Lean:** `proofs/lean/AxiomIC/Two/*.lean`. Audit with `lake env lean Verify2.lean`. The axiom list is standard only.
- **Proof write-up:** `proofs/informal/AX-IC-0004_0005_two_complexity.md`, and the manuscript §3–4.
- **Certificates:** `results/AX-IC-0005-certificates.json` (8 entries), checked by `verification/verify_certificates.py`.
- **Computation records:**
  - `results/2026-11-30-two-complexity.md`;
  - `results/2026-11-30-asymptotic-search.md` (table to 2·10⁹, heuristic search).
- **Exact table to 2·10⁹:** regenerate with `build/lcomplexity 2 1000000000 FILE` (124 s, 1 GB). It is not committed.
- **Heuristic search:** `experiments/python/ub_search.py`, with the reproducing run in `ub_experiments.py`.

## Environment / resources
- **Lean:** Lean 4.36.0 + Mathlib v4.36.0. The full build takes about 2–4 min and about 1.5 GB.
- **Disk:** about 20 GB free.
- **Not installed:** LaTeX (needs approval: BasicTeX or tectonic via Homebrew).
- **Budget incident:** one run of the hypothesis checker reached 2.5 GB RSS. It was fixed: the chunk size is now 10M.

## Failed approaches / obstacles
FA-1–FA-4 as before. New ones:
- **Heuristic search budget:** depth 2 with y ≤ 16 is too weak at r = 64 (the ratio got worse than at r = 48). A deeper search costs exponentially more.
- **Least failing exponent:** cannot be settled by tables. The values with s ≥ r for r ≥ 12 are beyond 2·10⁹.

## Recommended next actions
1. **Supervisor decisions:**
   - approve a LaTeX install (to compile the manuscript);
   - review the correspondence drafts;
   - decide on the review route.
2. **PO-5:** formalize Zhang Cor 4, which makes AX-IC-0004 fully unconditional.
3. **AX-IC-0006:** targeted search for savings in 2^s 3^r, r = 10..15, at s ≥ r (n up to about 10^12), using the heuristic search with larger depth on just these targets.
4. **AX-IC-0007:** a structured search over cyclotomic constructions for 3^{2^k} and 3^{48k}, to push λ₆ down.
5. Zhang Q2/Q4/Q5: cheap falsification with the same machinery.
