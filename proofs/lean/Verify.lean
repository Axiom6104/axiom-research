import AxiomIC
open AxiomIC

-- Statements exactly as proved (printed for faithfulness review):
#check @AxiomIC.val_le_E
#check @AxiomIC.eE_spec
#check @AxiomIC.E_isGreatest
#check @AxiomIC.selfridge
#check @AxiomIC.C_pow_three
#check @AxiomIC.E_closed
#print AxiomIC.C
#print AxiomIC.E

-- Axiom audit:
#print axioms AxiomIC.val_le_E
#print axioms AxiomIC.eE_spec
#print axioms AxiomIC.E_isGreatest
#print axioms AxiomIC.selfridge
#print axioms AxiomIC.C_pow_three
#print axioms AxiomIC.E_closed

-- Sanity: E agrees with A000792 on small values (kernel-checked by decide).
example : (List.range 13).map E = [1, 1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 81] := by decide
-- Non-vacuity: concrete instances of the main theorems.
example : C 27 = 9 := by simpa using C_pow_three (m := 3) (by norm_num)
example : (10 : ℕ) ^ 3 ≤ 3 ^ C 10 := selfridge (by norm_num)
