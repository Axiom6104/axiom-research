/-
Axiom Research — integer complexity: basic definitions.

An expression is a binary tree whose leaves are the constant 1 and whose
internal nodes are `+` or `×`.  `C n` is the least number of leaves of an
expression with value `n` (for `n ≥ 1`; `C 0 = 0` is a junk value, since no
expression has value 0).
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Bounds.Basic

namespace AxiomIC

/-- Arithmetic expressions built from `1`, `+`, `×`. -/
inductive Expr where
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving DecidableEq, Repr

namespace Expr

/-- The value of an expression. -/
def val : Expr → ℕ
  | one => 1
  | add a b => a.val + b.val
  | mul a b => a.val * b.val

/-- The number of occurrences of `1` in an expression. -/
def ones : Expr → ℕ
  | one => 1
  | add a b => a.ones + b.ones
  | mul a b => a.ones + b.ones

theorem one_le_ones (e : Expr) : 1 ≤ e.ones := by
  induction e with
  | one => simp [ones]
  | add a b ha _ => simp only [ones]; omega
  | mul a b ha _ => simp only [ones]; omega

theorem one_le_val (e : Expr) : 1 ≤ e.val := by
  induction e with
  | one => simp [val]
  | add a b ha _ => simp only [val]; omega
  | mul a b ha hb => simp only [val]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- `1 + 1 + ⋯ + 1` with `k + 1` ones. -/
def unary : ℕ → Expr
  | 0 => one
  | k + 1 => add (unary k) one

theorem unary_val (k : ℕ) : (unary k).val = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [unary, val, ih]

theorem unary_ones (k : ℕ) : (unary k).ones = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [unary, ones, ih]

end Expr

open Expr

/-- Integer complexity: the least number of ones in an expression of value `n`.
For `n = 0` the set is empty and `sInf ∅ = 0` (junk value). -/
noncomputable def C (n : ℕ) : ℕ := sInf {k | ∃ e : Expr, e.val = n ∧ e.ones = k}

theorem C_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {k | ∃ e : Expr, e.val = n ∧ e.ones = k}.Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨m + 1, unary m, unary_val m, unary_ones m⟩

/-- `C n` is attained by some expression. -/
theorem C_spec {n : ℕ} (hn : 1 ≤ n) : ∃ e : Expr, e.val = n ∧ e.ones = C n :=
  Nat.sInf_mem (C_nonempty hn)

/-- Any expression gives an upper bound on the complexity of its value. -/
theorem C_le_ones (e : Expr) : C e.val ≤ e.ones :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

theorem one_le_C {n : ℕ} (hn : 1 ≤ n) : 1 ≤ C n := by
  obtain ⟨e, -, he⟩ := C_spec hn
  rw [← he]; exact e.one_le_ones

theorem C_le_self {n : ℕ} (hn : 1 ≤ n) : C n ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := C_le_ones (unary m)
  rwa [unary_val, unary_ones] at h

end AxiomIC
