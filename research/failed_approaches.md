# Failed approaches and dead ends

Record each failure with the precise obstacle, so that it is not repeated.

## FA-1: rendering arXiv PDFs locally (2026-11-30)
- **What failed:** WebFetch on arXiv PDFs returned undecoded binary. The Read tool could not render the PDFs because `pdftoppm` (poppler) is not installed.
- **Workaround:** use the ar5iv HTML (`ar5iv.labs.arxiv.org/html/<id>`) or arXiv HTML (`arxiv.org/html/<id>`) renderings.
- **Remaining obstacle:** papers without an HTML rendering need either poppler (a Homebrew install, which needs approval) or text pasted in by the supervisor.

## FA-2: brute-force finite checks of C(2ⁿ) = 2n beyond the literature (assessment, not attempted)
- A full table to N costs about N bytes of memory and roughly N^1.3 time with our engine (10⁸ takes 4.6 s and 200 MB). Even 2⁴⁰ would need about 1 TB of memory.
- The literature is already at 2^126 (He 2023). Brute force cannot contribute here, so it is not a direction.

## FA-3: extending the proved range of C(2^a 3^k) = 2a+3k beyond a = 48 (RD-1), assessment only
- **Obstacle:** Altman's Algorithm 10 roughly doubles in running time with each step in a, and a = 48 took about 20 h (2016 laptop).
  - A ten-fold faster reimplementation would gain only about 3 steps.
  - For k = 0, He's exact search to 2^126 already supersedes it.
- **Not attempted.**

## FA-4: naive generalization of the L_p(r) induction (2026-11-30)
- **The induction does not go further.** It stops at L₃(10) and L₅(6), where the sum case y = 2 needs a level-3 classification. The statement itself *fails* at L₃(16) and L₅(10) (see AX-IC-0005).
- **It does not extend to p = 7.** L₇(2) is already false: ‖98‖₂ = 8 < 1 + 2·4. This is the 2-complexity analogue of ‖5⁶‖ < 6‖5‖ in integer complexity.
- **Binary weight alone cannot characterize level 3.** Odd parts at level ≤ 3 have weights up to 8 (`level_explore.py`), while w(3^10 − 1) = 8.

## FA-5: an untested "reproduction" script (2026-11-30, session 4)
- **What happened:** `experiments/python/ub_experiments.py` was committed in session 3 as the script that reproduces the heuristic-search run. It had never been executed from the repository: the actual run used an ad-hoc scratch copy. Its repository-root computation (`parents[1]`) was wrong, so it failed on import. The same bug was in `ub_first_failure.py` (session 4).
- **Fix:** `parents[2]`. Both scripts are re-run from the repository (see the RESEARCH_LOG).
- **Lesson:** a reproduction script counts as verified only after it has been run from a clean checkout.

## FA-6: the verification script silently skipped its sync check (found in session 5)
- **What happened:** `scripts/verify_lean_package.sh` used `${PYTHON:-python3}` *after* `cd proofs/lean`. With a relative `PYTHON=.venv/bin/python` the interpreter was not found, and step 5 printed "skipped" while the script still reported success.
  - The session-4 fresh-clone run used an absolute path, so that run was valid.
  - One later in-repository run skipped step 5.
- **Fix:** resolve the interpreter before changing directory, prefer the repo venv, and **fail** instead of skipping.
- **Check after the fix:** all 5 generated files were confirmed in sync.
- **Lesson:** verification steps must fail closed.

## FA-7: proving level(2^s q − 4) ≥ 3 directly, without Zhang's Cor 4 (session 5)
- **Idea:** for s ≥ 3, n = 2^s q − 4 ≡ 4 (mod 8). Its root split is then a sum, the split 2·(n/2), or a product (2A)(2B) with AB = 2^(s−2)q − 1 odd.
  - If both weights wt(A), wt(B) ≥ 3, Cor 2 suffices.
  - If wt(A) = 2, then A = 2^t + 1 has defect only 1 − log₂(1+2^−t) ≥ 0.415. The bound then requires frac(log₂ q) > 0.585, or > 0.322 when A = 3 is excluded because p ∤ A.
- **Obstacle:** the condition fails for q = 3^12 (fractional part 0.02) and q = 5^7 (0.25).
- **Conclusion:** Cor 4 (the level-2 classification) cannot be bypassed this way for all q. The extension stays conditional on Zhang's published Cor 4.

## FA-8: Over-budget memory in an ad-hoc table scan (2026-12-01)
- **What happened:** a level-3 data scan used 10⁸-element int64 chunks and peaked at 2.93 GB RSS.
- **Lesson:** ad-hoc scans of the 10⁹ table must use chunks of ≤ 10⁷ elements and avoid temporaries of the full chunk size.
