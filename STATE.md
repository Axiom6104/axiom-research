# STATE: Axiom working memory

**Last updated:** 2026-11-30 (end of session 1).
**Read this file after `CLAUDE.md` at the start of every session.**

## Current research objective
Phase 1 (initialization) is complete. Pending the supervisor's decision, the next
objective is **RD-1**: rebuild the defect-classification machinery of Altman–Zelinsky
and Altman, with the goal of extending the rigorous range of C(2^a 3^k) = 2a + 3k
beyond a ≤ 48. Run **RD-2** (Lean foundations) in parallel once the toolchain is
approved. See `research/roadmap.md` for the ranked portfolio of 12 directions.

## Milestones
| Milestone | Status |
|---|---|
| M0: lab initialized | ✅ reached |
| M1: literature mapped | ◐ partial (first pass; key full texts outstanding) |
| M2: trusted computational baseline | ✅ reached (n ≤ 10⁸, validated) |
| M3: formal definitions | ⛔ blocked on Lean install approval |
| M4–M10 | not started |

## Active hypotheses
- **AX-IC-0001** C(2ⁿ) = 2n: established for n ≤ 48 (literature); open in general.
- **AX-IC-0002** C(2^a 3^k) = 2a + 3k: established for a ≤ 48; open in general.
- **AX-IC-0003** pruning slack: Proposed, weak evidence, low priority.

## Established results we rely on
- **ER-1, the recurrence:** proved informally in `proofs/informal/recurrence.md`.
- **ER-2, the E(k) closed form (Selfridge bound):** validated numerically, **not proved here**.
- **ER-6, Altman–Zelinsky Thm 1.6 (δ < 1):** reproduced exactly for n ≤ 10⁸.

Full table: `research/established_results.md`.

## Pending proof obligations
- **PO-1:** write a complete informal proof of the E(k) closed form, i.e. the largest n with C(n) ≤ k. It is the first Lean target.
- **PO-2:** formalize the recurrence in Lean (after approval).

## Computational findings
- **Table:** exact C(n) for n ≤ 10⁸ in 4.6 s and 200 MB with the C++ engine. Record: `results/2026-11-30-baseline-validation.md`.
- **Reproduce:** run `scripts/run_validation.sh` (about 17 s).
- **Not stored:** the table itself (100 MB, gitignored `*.bin`). Regenerate it with `build/complexity N out.bin`.

## Failed approaches / obstacles
- **FA-1:** arXiv PDFs can't be read here (no poppler). Use the ar5iv or arXiv HTML renderings instead.
- **FA-2:** brute-force extension of the C(2ⁿ) check is pointless, since the literature already reaches 2^126.

## Unresolved verification and environment issues
1. **No Lean toolchain or Mathlib.** elan 4.5.0 is present. An accidental auto-download of Lean v4.36.0 was stopped, leaving about 256 MB in `~/.elan/tmp/` and a lock file in `~/.elan/toolchains/`. **The supervisor must decide** whether to install a pinned toolchain and Mathlib (several GB; about 31 GB of disk is free) and whether to clean up those leftovers.
2. **No LaTeX** (`pdflatex`, `latexmk`) and **no poppler**. Neither is needed yet.
3. **Repo location.** The original working directory `.../axiom-research-mac/axiom-research` no longer exists. The git repo (remote `Axiom6104/axiom-research`) is `/Users/chase/Desktop/axiom-research-mac`, and all work is there.
4. **Nothing pushed.** Local commits only. Pushing needs approval.

## Key file locations
- **Engine:** `experiments/python/complexity.py`, `experiments/cpp/complexity.cpp`.
- **Validation:** `tests/`, `verification/`, `scripts/run_validation.sh`.
- **Literature:** `research/literature/README.md`, `research/bibliography.bib`.
- **Portfolio and recommendation:** `research/roadmap.md`.

## Unresolved questions
- **Q1 (RD-1):** why does Altman's verification stop at a = 48? Read arXiv:1606.03635 in full (ar5iv HTML) and record its algorithm, theorem number and bottleneck.
- **Q2:** what exactly are Zhang's (2024) open questions on 2-complexity? This could re-rank RD-6.
- **Q3:** what is Zelinsky's 2022 method? This would let us assess RD-5's tractability.
- **Q4:** has anything since 2023 extended a ≤ 48? None found so far.

## Recommended next actions (in order)
1. Read Altman 2018 (arXiv:1606.03635) in full and answer Q1. Then re-assess RD-1.
2. Write the proof of PO-1 (the E(k) / Selfridge bound) in `proofs/informal/`.
3. If Lean is approved: pin the toolchain, create the `proofs/lean` Lake project, and formalize `Expr`, `val`, `ones` and C.
4. Read Zhang 2024 and Zelinsky 2022 (answering Q2 and Q3), and update the roadmap scores.
5. Start RD-1 stage 1: compute B_r (Altman–Zelinsky leaders) for r up to 12δ(2), and compare with Thm 5.1 and with the table to 10⁸.
