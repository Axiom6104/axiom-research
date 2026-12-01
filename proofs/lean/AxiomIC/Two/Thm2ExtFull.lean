/-
Axiom Research — the extension, now UNCONDITIONAL: Zhang's Corollary 4 is proved
(`zhangCor4_holds`, via the level-2 classification in `Level2Class.lean`), so:
  ‖2^m·6^r‖₂ = m + 3r for 1 ≤ r ≤ 12,   ‖2^m·10^r‖₂ = m + 4r for 1 ≤ r ≤ 7.
-/
import AxiomIC.Two.Level2Class
import AxiomIC.Two.Thm2ExtX

namespace AxiomIC.Two

theorem C2_two_pow_mul_six_pow_eq_r12 (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 12) :
    C2 (2 ^ m * 6 ^ r) = m + 3 * r :=
  C2_two_pow_mul_six_pow_eq_ext zhangCor4_holds m r hr1 hr

theorem C2_two_pow_mul_ten_pow_eq_r7 (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) :
    C2 (2 ^ m * 10 ^ r) = m + 4 * r :=
  C2_two_pow_mul_ten_pow_eq_ext zhangCor4_holds m r hr1 hr

end AxiomIC.Two
