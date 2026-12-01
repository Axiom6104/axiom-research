/-
Axiom Research — the general ℓ-complexity `CL 2` coincides with the 2-complexity `C2`
used in `AxiomIC.Two`.
-/
import AxiomIC.Ell.Basic
import AxiomIC.Two.Basic

namespace AxiomIC.Ell

open AxiomIC

theorem valL_two (e : Expr) : valL 2 e = Two.val2 e := by
  induction e with
  | one => rfl
  | add a b ha hb => simp [valL, Two.val2, ha, hb]
  | mul a b ha hb => simp [valL, Two.val2, ha, hb]

theorem CL_two_eq_C2 (n : ℕ) : CL 2 n = Two.C2 n := by
  unfold CL Two.C2
  simp only [valL_two]

end AxiomIC.Ell
