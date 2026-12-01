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
lake env lean Verify.lean  # PO-1 audit
lake env lean Verify2.lean # 2-complexity audit (statements + #print axioms)
```

## Contents and status
| File | Content | Status |
|---|---|---|
| `AxiomIC/Basic.lean` | `Expr` (1, +, ×), `val`, `ones`, `C n := sInf {k \| ∃ e, val e = n ∧ ones e = k}` | ✅ |
| `AxiomIC/MaxValue.lean` | **PO-1:** `E`, `E_isGreatest`, **`selfridge`**, `C_pow_three` | ✅ formally verified |
| `AxiomIC/Two/Basic.lean` | 2-complexity `C2` (leaves = 2), plus (F1) `le_pow_C2`, (F2) `C2_two_pow`, (F3) `C2_mul_le`, (F5) `decompose` | ✅ |
| `AxiomIC/Two/Weight.lean` | binary weight `wt` (kernel-computable `wtF`), `wt_shift_add`, `wt_lower` | ✅ |
| `AxiomIC/Two/Induction.lean` | hypotheses `ZhangCor2`, `ZhangCor4` (definitions, **not axioms**); `y_bound`, `x_range`, `factor`, the general induction `step` | ✅ |
| `AxiomIC/Two/SumCases.lean` | 14 sum-case proofs, **generated** by `scripts/gen_lean_sumcases.py` and checked by Lean | ✅ |
| `AxiomIC/Two/Thm2Ext.lean` | **AX-IC-0004:** `L3`, `L5`, `C2_two_pow_mul_six_pow`, `C2_two_pow_mul_ten_pow` | ✅ conditional on Cor 2 and Cor 4 |
| `AxiomIC/Two/ZhangCor2.lean` | **Zhang's Cor 2 proved** (`zhangCor2_holds`, via `top_band`); `…_cor4` versions of AX-IC-0004 | ✅ conditional **only on Cor 4** |
| `AxiomIC/Two/Conj2Disproof.lean` | **AX-IC-0005:** certificates (`decide`), `zhang_conj2_six_false`, `zhang_conj2_ten_false`, bounds for all r ≥ 16 / r ≥ 10, `C2_six_pow_16k` | ✅ **unconditional** |
| `AxiomIC/Two/Asymptotic.lean` | `C2_six_pow_48k` (≤ 139k), `C2_ten_pow_30k` (≤ 114k) | ✅ unconditional |
| `Verify.lean`, `Verify2.lean` | statement printouts, `#print axioms`, sanity checks | audit files |

**Session 4 additions (all unconditional):**
- `LowerBoundTools.lean` and `SpecificBounds.lean` (generated): bypass Zhang's Cor 4.
- `SumCasesU.lean` (generated) and `Thm2ExtU.lean`: **AX-IC-0004 with no hypotheses** (`C2_two_pow_mul_six_pow_eq`, `C2_two_pow_mul_ten_pow_eq`).
- `Faithfulness.lean`: Zhang's recursive definition; Cor 2 in literal form.
- `Limits.lean`: limit statements via Fekete.

See **`PACKAGE.md`** for exact versions, reproduction instructions and measured resources, and `Audit.lean` / `audit.expected` for the audit.

**Not done:** a standalone formalization of Zhang's Cor 4. It is not needed by any of our results. atlas-lean's formalization (licence NOASSERTION) was not used.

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
