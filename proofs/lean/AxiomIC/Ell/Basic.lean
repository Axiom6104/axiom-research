/-
Axiom Research — general ℓ-complexity (Zhang, INTEGERS 24 (2024) A109, §1):
for n ∈ ℓℤ⁺, ‖n‖_ℓ is the least number of copies of ℓ needed to write n with +, ×.
Leaves of `Expr` are evaluated as `l`.
-/
import AxiomIC.Basic

namespace AxiomIC.Ell

open AxiomIC

/-- Value of an expression whose leaves are all the constant `l`. -/
def valL (l : ℕ) : Expr → ℕ
  | .one => l
  | .add a b => valL l a + valL l b
  | .mul a b => valL l a * valL l b

/-- ℓ-complexity (junk value 0 when no expression has value `n`). -/
noncomputable def CL (l n : ℕ) : ℕ := sInf {k | ∃ e : Expr, valL l e = n ∧ e.ones = k}

theorem valL_unary (l k : ℕ) : valL l (Expr.unary k) = l * (k + 1) := by
  induction k with
  | zero => simp [Expr.unary, valL]
  | succ k ih => simp only [Expr.unary, valL, ih]; ring

/-- `n` is expressible: a positive multiple of `l` (with `l ≥ 1`). -/
theorem CL_nonempty {l n : ℕ} (hl : 1 ≤ l) (hn : l ∣ n) (hpos : 0 < n) :
    {k | ∃ e : Expr, valL l e = n ∧ e.ones = k}.Nonempty := by
  obtain ⟨t, rfl⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hpos
    · omega⟩
  exact ⟨m + 1, Expr.unary m, valL_unary l m, Expr.unary_ones m⟩

theorem CL_spec {l n : ℕ} (hl : 1 ≤ l) (hn : l ∣ n) (hpos : 0 < n) :
    ∃ e : Expr, valL l e = n ∧ e.ones = CL l n :=
  Nat.sInf_mem (CL_nonempty hl hn hpos)

theorem CL_le_ones (l : ℕ) (e : Expr) : CL l (valL l e) ≤ e.ones :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

/-- An expression with `k` copies of `l ≥ 2` has value at most `l ^ k`. -/
theorem valL_le_pow {l : ℕ} (hl : 2 ≤ l) (e : Expr) : valL l e ≤ l ^ e.ones := by
  induction e with
  | one => simp [valL, Expr.ones]
  | add a b ha hb =>
    simp only [valL, Expr.ones, pow_add]
    have h1 : l ≤ l ^ a.ones := Nat.le_self_pow (by have := a.one_le_ones; omega) l
    have h2 : l ≤ l ^ b.ones := Nat.le_self_pow (by have := b.one_le_ones; omega) l
    nlinarith
  | mul a b ha hb =>
    simp only [valL, Expr.ones, pow_add]
    exact Nat.mul_le_mul ha hb

/-- `n ≤ l ^ CL l n` (so `CL l n ≥ log_l n`). -/
theorem le_pow_CL {l n : ℕ} (hl : 2 ≤ l) (hn : l ∣ n) (hpos : 0 < n) : n ≤ l ^ CL l n := by
  obtain ⟨e, he, hc⟩ := CL_spec (by omega) hn hpos
  calc n = valL l e := he.symm
    _ ≤ l ^ e.ones := valL_le_pow hl e
    _ = l ^ CL l n := by rw [hc]

/-- Multiplying by `l` costs at most one copy of `l`. -/
theorem CL_mul_l_le {l n : ℕ} (hl : 1 ≤ l) (hn : l ∣ n) (hpos : 0 < n) :
    CL l (l * n) ≤ CL l n + 1 := by
  obtain ⟨e, he, hc⟩ := CL_spec hl hn hpos
  have := CL_le_ones l (Expr.mul .one e)
  simp only [valL, Expr.ones, he, hc] at this
  omega

end AxiomIC.Ell
