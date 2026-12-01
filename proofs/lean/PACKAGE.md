# Lean verification package: 2-complexity of powers of 6 and 10

This directory is a self-contained Lean 4 project. It formally verifies the results of
`papers/2complexity/main.tex`, all of them **unconditionally**.

## What is verified (see `Audit.lean` and `audit.expected`)

| Statement | Lean name |
|---|---|
| ‖2^m·6^r‖₂ = m+3r for all m ≥ 0, 1 ≤ r ≤ 9 | `C2_two_pow_mul_six_pow_eq` |
| ‖2^m·10^r‖₂ = m+4r for all m ≥ 0, 1 ≤ r ≤ 5 | `C2_two_pow_mul_ten_pow_eq` |
| Zhang's Conjecture 2 is false (both parts) | `zhang_conj2_six_false`, `zhang_conj2_ten_false` |
| ‖2^m·6^r‖₂ ≤ m+3r−1 (r ≥ 16) and ‖2^m·10^r‖₂ ≤ m+4r−1 (r ≥ 10), all m | `C2_two_pow_mul_six_pow_le`, `C2_two_pow_mul_ten_pow_le` |
| lim ‖6^r‖₂/r exists and lies in [log₂ 6, 139/48]; lim ‖10^r‖₂/r exists and lies in [log₂ 10, 19/5] | `lim_six`, `lim_ten` |
| Zhang's Corollary 2, literal statement (re-proved) | `zhang_cor2_literal` |
| `C2` satisfies Zhang's recursive definition | `C2_two_eq`, `C2_isLeast_split` |

**Definition.** `C2 n := sInf {k | ∃ e : Expr, val2 e = n ∧ e.ones = k}`. Here `Expr` is the type of binary trees with leaves `one` and nodes `add`/`mul`, and `val2` evaluates every leaf as `2`. This is Zhang's definition, "the minimal number of 2's needed to express n … using only addition and multiplication (and parentheses)" (INTEGERS 24 (2024) A109, p. 2). `C2` takes a junk value of 0 when no expression exists (n odd or 0). Every theorem is about even positive n.

**Axioms.** Every theorem above depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or custom axioms are used. Small numeric facts are checked by the kernel (`decide`).

**What is NOT formalized.**
- Zhang's Corollary 4 and his Theorem 1(2) (the level-2 classification). Our results do not use them.
- The heuristic searches that *found* the certificates. Only the certificates themselves are checked.

## Exact versions
- elan 4.5.0 (`36ddaff58`).
- Lean `leanprover/lean4:v4.36.0` (commit `611c117b`).
- Mathlib tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Transitive dependencies, all pinned in `lake-manifest.json`:

  | Package | Commit |
  |---|---|
  | batteries | `b4b25a38` |
  | aesop | `66ff77cf` |
  | Qq | `ff055a2f` |
  | proofwidgets | `2f0f3520` |
  | plausible | `054b228c` |
  | LeanSearchClient | `4fb58e74` |
  | importGraph | `8370c640` |
  | Cli | `50810f72` |

- `audit.expected` SHA-256: `8288aa97cc02f0b109d4b4cc110371d817535efc12f3e45594d7c04f5746f875`.

## Reproduce
```sh
# install elan first: https://github.com/leanprover/elan
git clone https://github.com/Axiom6104/axiom-research.git   # (URL subject to the authors' approval)
cd axiom-research
scripts/verify_lean_package.sh
```

The script:
1. checks the pinned versions;
2. downloads **prebuilt** Mathlib (about 7 GB on disk; no local compilation);
3. builds the library;
4. scans for forbidden constructs;
5. checks that generated files match their generators;
6. compares the audit output byte-for-byte with `audit.expected`.

## Resources
Measured on an Apple M1 with 8 GB RAM.
- **Full `lake build`:** about 4 min. Max RSS 1.71 GB; peak private memory footprint 0.17 GB.
- **Why RSS is high:** it is dominated by clean, shared, memory-mapped Mathlib `.olean` files.

## Generated files
Three files are produced by scripts. They are untrusted, since Lean checks every proof in them, and their sync is checked in step 5:
- `AxiomIC/Two/SumCases.lean`, `AxiomIC/Two/SumCasesU.lean`: by `scripts/gen_lean_sumcases.py`;
- `AxiomIC/Two/SpecificBounds.lean`: by `scripts/gen_lean_specific_bounds.py`.
