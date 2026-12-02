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
| Zhang's Question 2(2) (ℓ = 2) and Question 4 have negative answers | `zhang_q2_2_l2_false`, `zhang_q4_false` |
| Zhang's Question 3 (every l > 1): some l^m₀·n ∈ A_l | `AxiomIC.Ell.zhang_q3` (general ℓ-complexity `CL`; `CL_two_eq_C2`) |
| ‖2^m·6^r‖₂ = m+3r for r ≤ 12 and ‖2^m·10^r‖₂ = m+4r for r ≤ 7 (unconditional) | `C2_two_pow_mul_six_pow_eq_r12`, `C2_two_pow_mul_ten_pow_eq_r7` |
| Zhang's Corollary 4, via his level-2 classification (re-proved) | `zhangCor4_holds`, `band_invariant` |
| **Zhang's Theorem 1, both parts, both directions** (his main theorem, literal statement) | `zhang_thm1_1`, `zhang_thm1_2` (`ZhangForms`) |
| Improved asymptotics: lim ‖6^r‖₂/r ≤ 23/8 = 2.875 (certificate ‖2·3^48‖₂ ≤ 91) | `lim_six_23_8`, `C2_six_pow_48_le_138` (`Asymptotic2.lean`) |
| AX-IC-0011 for levels 1, 2 (sharp mantissa bounds): 4n ≤ 3·2^(m+1), 16n ≤ 15·2^(m+1) for 2^m < n < 2^(m+1) | `mantissa_level1`, `mantissa_level2` |
| Addition-chain length is at most the 2-complexity: ℓ(n) ≤ ‖n‖₂ | `chainLen_le_C2` (`IsChain`, `chainLen`) |
| **Conditional on Thurber (1973)**, stated literally as the hypothesis `ThurberThm` (ν(n) ≥ 9 ⇒ ℓ(n) ≥ λ(n)+4): ‖2^m 6^r‖₂ = m+3r for r ≤ 14; ‖2^m 10^r‖₂ = m+4r for r ≤ 8 | `C2_two_pow_mul_six_pow_eq_r14`, `C2_two_pow_mul_ten_pow_eq_r8` (generated: `SpecificBoundsT`, `SumCasesT`) |

**Definition.** `C2 n := sInf {k | ∃ e : Expr, val2 e = n ∧ e.ones = k}`. Here `Expr` is the type of binary trees with leaves `one` and nodes `add`/`mul`, and `val2` evaluates every leaf as `2`. This is Zhang's definition, "the minimal number of 2's needed to express n … using only addition and multiplication (and parentheses)" (INTEGERS 24 (2024) A109, p. 2). `C2` takes a junk value of 0 when no expression exists (n odd or 0). Every theorem is about even positive n.

**Axioms.** Every theorem above depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or custom axioms are used. Small numeric facts are checked by the kernel (`decide`).

**What is NOT formalized.**
- Nothing from Zhang's paper is assumed. His Theorem 1 and Corollaries 2 and 4 are all proved.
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

- `audit.expected` SHA-256: `1e4af1d7f891f3c491bbe2741554ff9eabc0eeb031ddef1021e2dfdf89319f10`.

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
Measured on an Apple M1 with 8 GB RAM, Lean run directly under `/usr/bin/time -l`.

| Step | Max RSS | Private footprint |
|---|---|---|
| `lake exe cache get` (cache present) | 0.71 GB | small |
| `lake build` (all modules) | 1.71–2.25 GB per process (varies run to run; the maximum comes from the real-analysis modules) | 0.16–0.17 GB |
| `AxiomIC/Two/SpecificBounds.lean` | 1.82 GB | 0.49 GB |
| `AxiomIC/Two/Limits.lean`, `Faithfulness.lean`, `Audit.lean` (import real analysis) | **2.20–2.24 GB** | 0.31–0.32 GB |

**RSS versus working memory.** RSS is dominated by clean, shared, memory-mapped Mathlib `.olean` files, which the OS can reclaim. The private (working) memory never exceeded 0.5 GB.

**Over budget on RSS.** The three analysis-importing files *nominally exceed* a 2 GB RSS budget. This is recorded as a known deviation; the cause is Mathlib's real-analysis import closure (`Real.logb`, `Subadditive`).

**Timing.** The verification script took 42 s with all modules already built and Mathlib cached. A cold build of this library alone (Mathlib prebuilt) takes a few minutes.

## Generated files
Three files are produced by scripts. They are untrusted, since Lean checks every proof in them, and their sync is checked in step 5:
- `AxiomIC/Two/SumCases.lean`, `AxiomIC/Two/SumCasesU.lean`: by `scripts/gen_lean_sumcases.py`;
- `AxiomIC/Two/SpecificBounds.lean`: by `scripts/gen_lean_specific_bounds.py`.

## Memory note (2026-12-01)
- The full `lake build` peaked at 2.34 GB RSS, slightly above the 2 GB budget. Compiling `SpecificBoundsT.lean` alone peaked at 2.09 GB.
- As measured earlier, most of this RSS is shared, memory-mapped Mathlib `.olean` files rather than private memory.
- Two generated declarations use `set_option maxHeartbeats 1000000`. This only allows more elaboration time; it weakens nothing.
