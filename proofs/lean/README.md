# Lean 4 formalization: not yet set up

**Status (2026-11-30): blocked, awaiting supervisor approval.**

- `elan` 4.5.0 is installed at `~/.elan`, but **no Lean toolchain is installed**.
- Running `lean --version` made elan auto-download `v4.36.0`. Axiom stopped the
  download, which left a partial file of about 256 MB at `~/.elan/tmp/` and a lock at
  `~/.elan/toolchains/leanprover--lean4---v4.36.lock`. Neither has been removed;
  cleanup is the supervisor's decision.
- Mathlib is not present. A Mathlib project with its pre-built cache (`lake exe cache get`) typically needs several GB of disk. The disk has about 31 GB free (85% used).

## Planned first formalization (after approval)
1. `inductive Expr | one | add (a b : Expr) | mul (a b : Expr)`, with `val` and `ones`.
2. `C n := sInf {k | ∃ e, val e = n ∧ ones e = k}` for n ≥ 1, plus `C_le_self`.
3. The recurrence theorem (`proofs/informal/recurrence.md`).
4. The E(k) maximality theorem, giving the Selfridge bound (PO-1).
5. Certified small values, using a `decide`-friendly version of the recurrence proved equal to `C`.
