/-
Axiom Research — 2-complexity (Zhang, INTEGERS 24 (2024) A109, arXiv:2411.19364).

`C2 n` is the least number of copies of `2` in an expression built from `2`, `+`, `×`
whose value is `n`.  We reuse the expression trees of `AxiomIC.Basic`, evaluating
every leaf as `2`.
-/
import AxiomIC.Basic

namespace AxiomIC.Two

open AxiomIC

/-- Value of an expression whose leaves are all the constant `2`. -/
def val2 : Expr → ℕ
  | .one => 2
  | .add a b => val2 a + val2 b
  | .mul a b => val2 a * val2 b

/-- 2-complexity.  Junk value `0` when no expression has value `n` (n odd or 0). -/
noncomputable def C2 (n : ℕ) : ℕ := sInf {k | ∃ e : Expr, val2 e = n ∧ e.ones = k}

theorem two_dvd_val2 (e : Expr) : 2 ∣ val2 e := by
  induction e with
  | one => exact dvd_refl 2
  | add a b ha hb => exact dvd_add ha hb
  | mul a b ha _ => exact Dvd.dvd.mul_right ha _

theorem two_le_val2 (e : Expr) : 2 ≤ val2 e := by
  induction e with
  | one => exact le_rfl
  | add a b ha hb => simp only [val2]; omega
  | mul a b ha hb => simp only [val2]; nlinarith

theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- (F1) An expression with `k` twos has value at most `2^k`. -/
theorem val2_le_pow (e : Expr) : val2 e ≤ 2 ^ e.ones := by
  induction e with
  | one => simp [val2, Expr.ones]
  | add a b ha hb =>
    simp only [val2, Expr.ones, pow_add]
    have h1 := two_le_two_pow a.one_le_ones
    have h2 := two_le_two_pow b.one_le_ones
    nlinarith
  | mul a b ha hb =>
    simp only [val2, Expr.ones, pow_add]
    exact Nat.mul_le_mul ha hb

theorem val2_unary (k : ℕ) : val2 (Expr.unary k) = 2 * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Expr.unary, val2, ih]; ring

theorem C2_nonempty {n : ℕ} (hn : 2 ∣ n) (h2 : 2 ≤ n) :
    {k | ∃ e : Expr, val2 e = n ∧ e.ones = k}.Nonempty := by
  obtain ⟨t, rfl⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  exact ⟨m + 1, Expr.unary m, val2_unary m, Expr.unary_ones m⟩

theorem C2_spec {n : ℕ} (hn : 2 ∣ n) (h2 : 2 ≤ n) :
    ∃ e : Expr, val2 e = n ∧ e.ones = C2 n :=
  Nat.sInf_mem (C2_nonempty hn h2)

theorem C2_le_ones (e : Expr) : C2 (val2 e) ≤ e.ones :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

/-- (F1) `n ≤ 2 ^ C2 n`, i.e. `C2 n ≥ log₂ n`. -/
theorem le_pow_C2 {n : ℕ} (hn : 2 ∣ n) (h2 : 2 ≤ n) : n ≤ 2 ^ C2 n := by
  obtain ⟨e, he, hc⟩ := C2_spec hn h2
  calc n = val2 e := he.symm
    _ ≤ 2 ^ e.ones := val2_le_pow e
    _ = 2 ^ C2 n := by rw [hc]

theorem C2_ge_of_lt {y k : ℕ} (hy : 2 ∣ y) (hy2 : 2 ≤ y) (h : 2 ^ k < y) : k + 1 ≤ C2 y := by
  by_contra hc
  push Not at hc
  have h1 := le_pow_C2 hy hy2
  have h2 : 2 ^ C2 y ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- (F3) Submultiplicativity. -/
theorem C2_mul_le {x y : ℕ} (hx : 2 ∣ x) (hx2 : 2 ≤ x) (hy : 2 ∣ y) (hy2 : 2 ≤ y) :
    C2 (x * y) ≤ C2 x + C2 y := by
  obtain ⟨e1, h1, c1⟩ := C2_spec hx hx2
  obtain ⟨e2, h2, c2⟩ := C2_spec hy hy2
  have := C2_le_ones (Expr.mul e1 e2)
  simpa [val2, Expr.ones, h1, h2, c1, c2] using this

theorem C2_add_le {x y : ℕ} (hx : 2 ∣ x) (hx2 : 2 ≤ x) (hy : 2 ∣ y) (hy2 : 2 ≤ y) :
    C2 (x + y) ≤ C2 x + C2 y := by
  obtain ⟨e1, h1, c1⟩ := C2_spec hx hx2
  obtain ⟨e2, h2, c2⟩ := C2_spec hy hy2
  have := C2_le_ones (Expr.add e1 e2)
  simpa [val2, Expr.ones, h1, h2, c1, c2] using this

theorem C2_two_le : C2 2 ≤ 1 := C2_le_ones Expr.one

/-- (F2) `C2 (2^a) = a` for `a ≥ 1`. -/
theorem C2_two_pow {a : ℕ} (ha : 1 ≤ a) : C2 (2 ^ a) = a := by
  apply le_antisymm
  · induction a, ha using Nat.le_induction with
    | base => simpa using C2_two_le
    | succ k hk ih =>
      rw [pow_succ]
      calc C2 (2 ^ k * 2) ≤ C2 (2 ^ k) + C2 2 :=
            C2_mul_le (dvd_pow_self 2 (by omega)) (two_le_two_pow hk) (dvd_refl 2) le_rfl
        _ ≤ k + 1 := by have := C2_two_le; omega
  · have h := le_pow_C2 (dvd_pow_self 2 (by omega : a ≠ 0)) (two_le_two_pow ha)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

theorem even_two_pow_mul {m z : ℕ} (hz : 2 ∣ z) : 2 ∣ 2 ^ m * z := Dvd.dvd.mul_left hz _

theorem two_le_two_pow_mul {m z : ℕ} (hz : 2 ≤ z) : 2 ≤ 2 ^ m * z :=
  le_trans hz (Nat.le_mul_of_pos_left z (by positivity))

/-- Multiplying by `2^m` costs at most `m`. -/
theorem C2_two_pow_mul_le (m : ℕ) {z : ℕ} (hz : 2 ∣ z) (hz2 : 2 ≤ z) :
    C2 (2 ^ m * z) ≤ m + C2 z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    calc C2 (2 * (2 ^ k * z)) ≤ C2 2 + C2 (2 ^ k * z) :=
          C2_mul_le (dvd_refl 2) le_rfl (even_two_pow_mul hz) (two_le_two_pow_mul hz2)
      _ ≤ k + 1 + C2 z := by have := C2_two_le; omega

/-- `C2 (z * w^k) ≤ C2 z + k * C2 w`. -/
theorem C2_mul_pow_le {z w : ℕ} (hz : 2 ∣ z) (hz2 : 2 ≤ z) (hw : 2 ∣ w) (hw2 : 2 ≤ w) (k : ℕ) :
    C2 (z * w ^ k) ≤ C2 z + k * C2 w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : 2 ∣ z * w ^ k := Dvd.dvd.mul_right hz _
    have hzk2 : 2 ≤ z * w ^ k := le_trans hz2 (Nat.le_mul_of_pos_right z (by positivity))
    rw [pow_succ, ← mul_assoc]
    calc C2 (z * w ^ k * w) ≤ C2 (z * w ^ k) + C2 w := C2_mul_le hzk hzk2 hw hw2
      _ ≤ C2 z + (k + 1) * C2 w := by rw [add_mul, one_mul]; omega

/-- (F5) Top-level split of an optimal expression. -/
theorem decompose {n : ℕ} (hn : 2 ∣ n) (h4 : 4 ≤ n) :
    ∃ x y, 2 ∣ x ∧ 2 ∣ y ∧ 2 ≤ x ∧ 2 ≤ y ∧ (x + y = n ∨ x * y = n) ∧ C2 x + C2 y = C2 n := by
  obtain ⟨e, he, hc⟩ := C2_spec hn (by omega)
  cases e with
  | one => simp [val2] at he; omega
  | add a b =>
    refine ⟨val2 a, val2 b, two_dvd_val2 a, two_dvd_val2 b, two_le_val2 a, two_le_val2 b,
      Or.inl he, le_antisymm ?_ ?_⟩
    · have h1 := C2_le_ones a; have h2 := C2_le_ones b
      simp only [Expr.ones] at hc; omega
    · rw [← he]; exact C2_add_le (two_dvd_val2 a) (two_le_val2 a) (two_dvd_val2 b) (two_le_val2 b)
  | mul a b =>
    refine ⟨val2 a, val2 b, two_dvd_val2 a, two_dvd_val2 b, two_le_val2 a, two_le_val2 b,
      Or.inr he, le_antisymm ?_ ?_⟩
    · have h1 := C2_le_ones a; have h2 := C2_le_ones b
      simp only [Expr.ones] at hc; omega
    · rw [← he]; exact C2_mul_le (two_dvd_val2 a) (two_le_val2 a) (two_dvd_val2 b) (two_le_val2 b)

end AxiomIC.Two
