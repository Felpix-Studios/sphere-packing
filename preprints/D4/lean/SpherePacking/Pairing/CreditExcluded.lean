import CreditPanels
import CreditShape

/-! Four of the ten sorted panels are empty by the Gram determinant.
No coefficient bound is needed on an empty domain. -/
noncomputable section
namespace D4.Pin.Charge.Panel

theorem range_upper {i : Part} {x : ℝ} (h : Inside i x) : -1 ≤ x ∧ x ≤ upper := by
  fin_cases i <;> norm_num [Inside,lo,hi,upper] at * <;> constructor <;> linarith

theorem excluded00 (F : ℝ → ℝ → ℝ → ℝ) (k : Part) : Bound F 0 0 k := by
  intro x y z a b c h
  exfalso
  have g : 0 ≤ Physical.det₃ z x y := by unfold Physical.det₃ at *; linarith only [h]
  have p := Quartet.proj (range_upper c).1 (range_upper c).2 g
  have u := (range_upper c).2
  norm_num [Inside,lo,hi,upper] at a b u
  nlinarith only [a.2,b.2,p,u,sq_nonneg (x+y+2)]

theorem excluded022 (F : ℝ → ℝ → ℝ → ℝ) : Bound F 0 2 2 := by
  intro x y z a b c h
  exfalso
  have p := Quartet.proj (range_upper a).1 (range_upper a).2 h
  norm_num [Inside,lo,hi,show (2 : Part) ≠ 0 by decide,show (2 : Part) ≠ 1 by decide] at a b c
  nlinarith only [a.2,b.1,c.1,p,sq_nonneg (y+z-1)]

#print axioms excluded00
#print axioms excluded022
end D4.Pin.Charge.Panel
