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
