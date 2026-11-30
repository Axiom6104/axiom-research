# Lean 4 formalization (AxiomIC)

**Toolchain (pinned):**
- Lean `v4.36.0`, release commit `611c117b` (see `lean-toolchain`).
- Mathlib tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The pinned dependencies are recorded in `lake-manifest.json`.

**Installation (2026-11-30):**
- The elan toolchain is in `~/.elan/toolchains/leanprover--lean4---v4.36.0` (3.0 GB).
- Mathlib came from the precompiled cache (`lake exe cache get`: 9117 files, nothing compiled locally). `.lake/` takes 7.3 GB and is gitignored.
- About 21 GB of disk was left free.

## Build and verify
```sh
cd proofs/lean
lake exe cache get        # once, after cloning (downloads prebuilt Mathlib)
lake build                # builds AxiomIC (~2 min, ~1.5 GB peak RSS on M1 8 GB)
lake env lean Verify.lean # prints statements + `#print axioms` audit
```

## Contents and status
| File | Content | Status |
|---|---|---|
| `AxiomIC/Basic.lean` | `Expr` (1, +, ×), `val`, `ones`, `C n := sInf {k \| ∃ e, val e = n ∧ ones e = k}`, `C_spec`, `C_le_ones`, `C_le_self` | ✅ compiles |
| `AxiomIC/MaxValue.lean` | **PO-1:** `E` (recursive), `E_closed`, `val_le_E`, `eE_spec`, `E_isGreatest`, **`selfridge : 1 ≤ n → n^3 ≤ 3^C n`**, `C_pow_three : C (3^m) = 3m` | ✅ **formally verified** |
| `Verify.lean` | Prints the statements, the axiom audit, and `decide` sanity checks against A000792 | audit file |

**Axiom audit:** every main theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry`, `admit`, `native_decide` or custom axiom.
Small cases are kernel-checked by `decide`.

**Faithfulness:**
- `C` is the minimum, over all binary {1,+,×} trees with value n, of the number of leaves. This is exactly the definition in the directive and in the literature.
- `C 0 = 0` is a junk value, and every theorem assumes `1 ≤ n`.
- The theorem `selfridge` is the exact-integer form of C(n) ≥ 3 log₃ n.

## Next
- PO-2: the recurrence theorem (`C n = min …`).
- AX-IC-0004 for 2-complexity, taking Zhang's Theorem 1 as an explicit hypothesis.
