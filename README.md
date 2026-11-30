# Axiom Research

An AI-assisted computational mathematics laboratory, working under human supervision.
*Conjecture. Compute. Prove.*

**Current domain:** integer complexity. C(n) is the minimum number of 1's needed to
write n using +, × and parentheses. The anchor problem is the open conjecture
C(2ⁿ) = 2n. It is proved for n ≤ 48 (Altman 2018) and checked by computer up to 2^126
(He 2023).

## Status
- **Laboratory initialized.**
- **Validated exact table of C(n) for n ≤ 10⁸**, checked against OEIS A005245, A005520 and A000792 and against Altman–Zelinsky (2012) Thm 1.6.
- **Literature survey:** first pass done (`research/literature/README.md`).
- **Research portfolio:** see `research/roadmap.md`.
- **No original results yet.**

## Reproduce
```sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
scripts/run_validation.sh            # full pipeline to n <= 10^8 (~20 s, ~650 MB on an M1)
scripts/run_validation.sh 10000000   # lighter run
```
Requirements: Python ≥ 3.11 and a C++17 compiler.

## Layout
- **Directive and agent memory:** `DIRECTIVE.md` (the founding directive), `CLAUDE.md` (operating rules), `STATE.md` (working memory), `RESEARCH_LOG.md` (chronology).
- **`research/`:** literature notes, bibliography, results, open problems, conjecture registry, roadmap.
- **Code and checks:** `experiments/` (implementations), `tests/`, `verification/`, `scripts/`.
- **`proofs/`:** informal proofs; Lean 4 (pending setup).
- **Data and records:** `data/external/` (OEIS oracles with checksums), `results/` (dated computational records).
