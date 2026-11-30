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
