/-
Axiom Research — 2-complexity bounds addition-chain length:  ℓ(n) ≤ ‖n‖₂  for even n ≥ 2.

Addition chains are represented by their *sets* of elements: a finite set `S ⊆ ℕ⁺` with
`1 ∈ S` in which every element other than 1 is a sum of two (not necessarily distinct)
elements of `S`.  Since all elements are positive, the summands are strictly smaller, so
listing `S` in increasing order gives an addition chain `1 = a₀ < a₁ < … < a_r` with
`r = |S| - 1`; conversely the element set of any addition chain (its entries are distinct
WLOG, repeated entries can be deleted) is such a set.  Hence `chainLen n` below is the
classical shortest addition-chain length ℓ(n).

Proof idea: induct on a 2-expression.  `2` ↦ {1, 2};  `x + y` ↦ S_x ∪ S_y ∪ {x+y}
(both contain 1 and 2);  `x · y` ↦ S_x ∪ x·S_y (sharing x = x·1).
-/
import AxiomIC.Two.Basic

namespace AxiomIC.Two

open AxiomIC

/-- `S` is the element set of an addition chain. -/
def IsChain (S : Finset ℕ) : Prop :=
  1 ∈ S ∧ (∀ c ∈ S, 1 ≤ c) ∧ ∀ c ∈ S, c ≠ 1 → ∃ a ∈ S, ∃ b ∈ S, a + b = c

/-- Shortest addition-chain length ℓ(n). -/
noncomputable def chainLen (n : ℕ) : ℕ :=
  sInf {r | ∃ S : Finset ℕ, IsChain S ∧ n ∈ S ∧ S.card = r + 1}

/-- Every chain containing an element other than 1 contains 2. -/
theorem two_mem_of_chain {S : Finset ℕ} (hS : IsChain S) :
    ∀ m, m ∈ S → m ≠ 1 → 2 ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hm1
  obtain ⟨-, hpos, hsum⟩ := hS
  obtain ⟨a, ha, b, hb, rfl⟩ := hsum m hm hm1
  have h1 := hpos a ha
  have h2 := hpos b hb
  by_cases ha1 : a = 1
  · by_cases hb1 : b = 1
    · subst ha1; subst hb1; exact hm
    · exact ih b (by omega) hb hb1
  · exact ih a (by omega) ha ha1

theorem exists_chain (e : Expr) :
    ∃ S : Finset ℕ, IsChain S ∧ val2 e ∈ S ∧ S.card ≤ e.ones + 1 := by
  induction e with
  | one =>
    refine ⟨{1, 2}, ⟨by simp, ?_, ?_⟩, by simp [val2], by simp [Expr.ones]⟩
    · intro c hc; simp at hc; omega
    · intro c hc hc1
      simp at hc
      rcases hc with rfl | rfl
      · exact absurd rfl hc1
      · exact ⟨1, by simp, 1, by simp, rfl⟩
  | add a b iha ihb =>
    obtain ⟨Sa, ⟨ha1, hapos, hasum⟩, hav, hac⟩ := iha
    obtain ⟨Sb, ⟨hb1, hbpos, hbsum⟩, hbv, hbc⟩ := ihb
    have ha2 : 2 ∈ Sa := two_mem_of_chain ⟨ha1, hapos, hasum⟩ (val2 a) hav
      (by have := two_le_val2 a; omega)
    have hb2 : 2 ∈ Sb := two_mem_of_chain ⟨hb1, hbpos, hbsum⟩ (val2 b) hbv
      (by have := two_le_val2 b; omega)
    refine ⟨insert (val2 a + val2 b) (Sa ∪ Sb), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [ha1]
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | hc | hc
      · have := two_le_val2 a; omega
      · exact hapos c hc
      · exact hbpos c hc
    · intro c hc hc1
      simp only [Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | hc | hc
      · exact ⟨val2 a, by simp [hav], val2 b, by simp [hbv], rfl⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hasum c hc hc1
        exact ⟨x, by simp [hx], y, by simp [hy], hxy⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hbsum c hc hc1
        exact ⟨x, by simp [hx], y, by simp [hy], hxy⟩
    · simp [val2]
    · have hu := Finset.card_union_add_card_inter Sa Sb
      have hi : ({1, 2} : Finset ℕ) ⊆ Sa ∩ Sb := by
        intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp [*]
      have hi2 := Finset.card_le_card hi
      have h12 : ({1, 2} : Finset ℕ).card = 2 := by decide
      have hins := Finset.card_insert_le (val2 a + val2 b) (Sa ∪ Sb)
      simp only [Expr.ones]
      omega
  | mul a b iha ihb =>
    obtain ⟨Sa, ⟨ha1, hapos, hasum⟩, hav, hac⟩ := iha
    obtain ⟨Sb, ⟨hb1, hbpos, hbsum⟩, hbv, hbc⟩ := ihb
    have hx2 := two_le_val2 a
    refine ⟨Sa ∪ Sb.image (val2 a * ·), ⟨by simp [ha1], ?_, ?_⟩, ?_, ?_⟩
    · intro c hc
      simp only [Finset.mem_union, Finset.mem_image] at hc
      rcases hc with hc | ⟨d, hd, rfl⟩
      · exact hapos c hc
      · have := hbpos d hd; nlinarith
    · intro c hc hc1
      simp only [Finset.mem_union, Finset.mem_image] at hc
      rcases hc with hc | ⟨d, hd, rfl⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hasum c hc hc1
        exact ⟨x, by simp [hx], y, by simp [hy], hxy⟩
      · by_cases hd1 : d = 1
        · subst hd1
          obtain ⟨x, hx, y, hy, hxy⟩ := hasum (val2 a) hav (by omega)
          exact ⟨x, by simp [hx], y, by simp [hy], by rw [hxy, mul_one]⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := hbsum d hd hd1
          refine ⟨val2 a * x, ?_, val2 a * y, ?_, by rw [← hxy, mul_add]⟩
          · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨x, hx, rfl⟩
          · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨y, hy, rfl⟩
    · simp only [val2, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨val2 b, hbv, rfl⟩
    · have hu := Finset.card_union_add_card_inter Sa (Sb.image (val2 a * ·))
      have hi : val2 a ∈ Sa ∩ Sb.image (val2 a * ·) := by
        simp only [Finset.mem_inter, Finset.mem_image]
        exact ⟨hav, 1, hb1, mul_one _⟩
      have hi2 : 1 ≤ (Sa ∩ Sb.image (val2 a * ·)).card := Finset.card_pos.mpr ⟨_, hi⟩
      have him := Finset.card_image_le (s := Sb) (f := (val2 a * ·))
      simp only [Expr.ones]
      omega

/-- **ℓ(n) ≤ ‖n‖₂** for every even `n ≥ 2`. -/
theorem chainLen_le_C2 {n : ℕ} (hn : 2 ∣ n) (h2 : 2 ≤ n) : chainLen n ≤ C2 n := by
  obtain ⟨e, he, hc⟩ := C2_spec hn h2
  obtain ⟨S, hS, hmem, hcard⟩ := exists_chain e
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hmem⟩
  have : chainLen n ≤ S.card - 1 :=
    Nat.sInf_le ⟨S, hS, he ▸ hmem, by omega⟩
  omega

end AxiomIC.Two
