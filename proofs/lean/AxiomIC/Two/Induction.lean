/-
Axiom Research — AX-IC-0004: the induction framework.

Hypotheses taken from Zhang (2024), stated exactly (in exponentiated, logarithm-free form):
* `ZhangCor2`: Corollary 2 — if an even `n` is not a sum of one or two powers of 2
  (equivalently its binary weight is ≥ 3) then `log₂ n + 1 ≤ ‖n‖₂`, i.e. `2n ≤ 2^‖n‖₂`.
* `ZhangCor4`: Corollary 4, "in particular" clause — if an even `n` is a sum of at least five
  distinct powers of 2 (binary weight ≥ 5) then `log₂ n + 2 ≤ ‖n‖₂`, i.e. `4n ≤ 2^‖n‖₂`.
These are *assumptions* of the theorems below, never axioms.
-/
import AxiomIC.Two.Weight

namespace AxiomIC.Two

/-- Zhang, Corollary 2 (weight form). -/
def ZhangCor2 : Prop := ∀ n, 2 ∣ n → 0 < n → 3 ≤ wt n → 2 * n ≤ 2 ^ C2 n

/-- Zhang, Corollary 4 ("in particular", weight form). -/
def ZhangCor4 : Prop := ∀ n, 2 ∣ n → 0 < n → 5 ≤ wt n → 4 * n ≤ 2 ^ C2 n

/-- The sum case is impossible for `n = 2^s q` with budget `s + R - 1`. -/
def SumOK (q R : ℕ) : Prop :=
  ∀ s, 1 ≤ s → ∀ x y, 2 ∣ x → 2 ∣ y → 2 ≤ y → y ≤ x → x + y = 2 ^ s * q →
    C2 x + C2 y + 1 ≤ s + R → False

/-- In the sum case, `y * q ≤ 2^R`. -/
theorem y_bound {q R s x y : ℕ} (hx : 2 ∣ x) (hy : 2 ∣ y) (hy2 : 2 ≤ y) (hyx : y ≤ x)
    (hxy : x + y = 2 ^ s * q) (hc : C2 x + C2 y + 1 ≤ s + R) : y * q ≤ 2 ^ R := by
  have hx2 : 2 ≤ x := le_trans hy2 hyx
  have h1 := le_pow_C2 hx hx2
  have h2 := le_pow_C2 hy hy2
  have h3 : 2 ^ (C2 x + C2 y + 1) ≤ 2 ^ (s + R) := Nat.pow_le_pow_right (by norm_num) hc
  rw [pow_add, pow_add, pow_add, pow_one] at h3
  have h4 : x * y ≤ 2 ^ C2 x * 2 ^ C2 y := Nat.mul_le_mul h1 h2
  have h5 : (x + y) * y ≤ 2 * (x * y) := by nlinarith
  have h6 : 2 ^ s * (q * y) ≤ 2 ^ s * 2 ^ R := by
    calc 2 ^ s * (q * y) = (x + y) * y := by rw [hxy]; ring
      _ ≤ 2 * (x * y) := h5
      _ ≤ 2 * (2 ^ C2 x * 2 ^ C2 y) := Nat.mul_le_mul_left 2 h4
      _ = 2 ^ C2 x * 2 ^ C2 y * 2 := by ring
      _ ≤ 2 ^ s * 2 ^ R := h3
  have := Nat.le_of_mul_le_mul_left h6 (by positivity)
  linarith [mul_comm y q]

/-- The larger summand exceeds `2^(s+K)`. -/
theorem x_range {q K s x y : ℕ} (hs : 1 ≤ s) (hq1 : 2 ^ K < q) (hgap : y + 2 * 2 ^ K < 2 * q)
    (hxy : x + y = 2 ^ s * q) : 2 ^ (s + K) < x := by
  have hP : 2 ≤ 2 ^ s := two_le_two_pow hs
  rw [pow_add]
  nlinarith

theorem close0 {x s K : ℕ} (hxe : 2 ∣ x) (hx2 : 2 ≤ x) (hlow : 2 ^ (s + K) < x)
    (hc : C2 x ≤ s + K) : False := by
  have h1 := le_pow_C2 hxe hx2
  have h2 : 2 ^ C2 x ≤ 2 ^ (s + K) := Nat.pow_le_pow_right (by norm_num) hc
  omega

theorem close1 (hZ : ZhangCor2) {x s K : ℕ} (hxe : 2 ∣ x) (hx2 : 2 ≤ x)
    (hlow : 2 ^ (s + K) < x) (hw : 3 ≤ wt x) (hc : C2 x ≤ s + K + 1) : False := by
  have h1 := hZ x hxe (by omega) hw
  have h2 : 2 ^ C2 x ≤ 2 ^ (s + K + 1) := Nat.pow_le_pow_right (by norm_num) hc
  rw [pow_succ] at h2
  omega

theorem close2 (hZ : ZhangCor4) {x s K : ℕ} (hxe : 2 ∣ x) (hx2 : 2 ≤ x)
    (hlow : 2 ^ (s + K) < x) (hw : 5 ≤ wt x) (hc : C2 x ≤ s + K + 2) : False := by
  have h1 := hZ x hxe (by omega) hw
  have h2 : 2 ^ C2 x ≤ 2 ^ (s + K + 2) := Nat.pow_le_pow_right (by norm_num) hc
  rw [pow_succ, pow_succ] at h2
  omega

/-- Divisors of `2^s p^r` (p an odd prime) split as `2^a p^i`, `2^b p^j`. -/
theorem factor {p s r x y : ℕ} (hp : p.Prime) (h : x * y = 2 ^ s * p ^ r) :
    ∃ a b i j, x = 2 ^ a * p ^ i ∧ y = 2 ^ b * p ^ j ∧ a + b = s ∧ i + j = r := by
  have hx : x ∣ 2 ^ s * p ^ r := ⟨y, h.symm⟩
  obtain ⟨k1, k2, hk1, hk2, rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk1
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk2
  refine ⟨a, s - a, i, r - i, rfl, ?_, by omega, by omega⟩
  have hpos : 0 < 2 ^ a * p ^ i := by have := hp.pos; positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h]
  calc 2 ^ s * p ^ r = (2 ^ a * 2 ^ (s - a)) * (p ^ i * p ^ (r - i)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' ha, Nat.add_sub_cancel' hi]
    _ = 2 ^ a * p ^ i * (2 ^ (s - a) * p ^ (r - i)) := by ring

theorem one_le_exp_of_even {p a i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : 2 ∣ 2 ^ a * p ^ i) :
    1 ≤ a := by
  by_contra ha
  have ha0 : a = 0 := by omega
  subst ha0
  rw [pow_zero, one_mul] at h
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm

/-- **Induction step.**  Product case via the induction hypothesis on `r` (and minimality
of `s`); the sum case is the hypothesis `hsum`. -/
theorem step (p c r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (IH : ∀ i, 1 ≤ i → i < r → ∀ s, 1 ≤ s → s + c * i ≤ C2 (2 ^ s * p ^ i))
    (hsum : SumOK (p ^ r) (c * r)) :
    ∀ s, 1 ≤ s → s + c * r ≤ C2 (2 ^ s * p ^ r) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro hs
  by_contra hlt
  push Not at hlt
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn_even : 2 ∣ 2 ^ s * p ^ r := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have hn4 : 4 ≤ 2 ^ s * p ^ r := by
    have h1 : 2 ≤ 2 ^ s := two_le_two_pow hs
    have h2 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow (by omega) p)
    nlinarith
  obtain ⟨x, y, hxe, hye, hx2, hy2, hsplit, hcost⟩ := decompose hn_even hn4
  rcases hsplit with hadd | hmul
  · rcases le_total y x with hyx | hxy
    · exact hsum s hs x y hxe hye hy2 hyx hadd (by omega)
    · exact hsum s hs y x hye hxe hx2 hxy (by omega) (by omega)
  · obtain ⟨a, b, i, j, rfl, rfl, hab, hij⟩ := factor hp hmul
    have ha := one_le_exp_of_even hp hp2 hxe
    have hb := one_le_exp_of_even hp hp2 hye
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      have hjr : j = r := by omega
      subst hjr
      have hCx : C2 (2 ^ a * p ^ 0) = a := by rw [pow_zero, mul_one]; exact C2_two_pow ha
      have := ihs b (by omega) hb
      omega
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      have hir : i = r := by omega
      subst hir
      have hCy : C2 (2 ^ b * p ^ 0) = b := by rw [pow_zero, mul_one]; exact C2_two_pow hb
      have := ihs a (by omega) ha
      omega
    · have h1 := IH i hipos (by omega) a ha
      have h2 := IH j hjpos (by omega) b hb
      have hcr : c * i + c * j = c * r := by rw [← mul_add, hij]
      omega

end AxiomIC.Two
