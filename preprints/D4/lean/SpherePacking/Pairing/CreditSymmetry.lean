import CreditExcluded
import CreditTriangle
import CreditExpansion

/-! Only physical triples contribute to the third-order bound. Extend
the price by zero elsewhere to use the ordinary panel sorting lemma. -/
noncomputable section
namespace D4.Pin.Charge.Polynomial
open Panel

private abbrev legal := Block.triangle upper upper

private lemma rotate {x y z : ℝ} (h : legal x y z) : legal z x y := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨e,f,a,b,c,d,by unfold Physical.det₃ at *; linarith only [g]⟩

private lemma flip12 {x y z : ℝ} (h : legal x y z) : legal y x z := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨c,d,a,b,e,f,by unfold Physical.det₃ at *; linarith only [g]⟩

private lemma flip23 {x y z : ℝ} (h : legal x y z) : legal x z y := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,b,e,f,c,d,by unfold Physical.det₃ at *; linarith only [g]⟩

private lemma swaps {x y z : ℝ} (h : legal x y z) :
    plain x y z = plain y x z ∧ plain x y z = plain x z y := by
  have hc : upper ≤ 1 := by norm_num [upper]
  obtain ⟨a,b⟩ := kernel_permute profile hc h
  obtain ⟨c,d⟩ := kernel_permute profile hc (rotate h)
  have e := (kernel_permute profile hc (rotate (rotate h))).1
  constructor
  · unfold plain extraThree
    rw [a,c,e,d]
    ring
  · unfold plain extraThree
    rw [a,c,e,b]
    ring

open scoped Classical in
private def restricted (x y z : ℝ) := if legal x y z then plain x y z else 0

private lemma restricted_eq {x y z : ℝ} (h : legal x y z) :
    restricted x y z = plain x y z := if_pos h

private theorem transpose12 (x y z : ℝ) : restricted x y z = restricted y x z := by
  by_cases h : legal x y z
  · rw [restricted_eq h,restricted_eq (flip12 h),(swaps h).1]
  rw [restricted,restricted,if_neg h,if_neg (fun p => h (flip12 p))]

private theorem transpose23 (x y z : ℝ) : restricted x y z = restricted x z y := by
  by_cases h : legal x y z
  · rw [restricted_eq h,restricted_eq (flip23 h),(swaps h).2]
  rw [restricted,restricted,if_neg h,if_neg (fun p => h (flip23 p))]

theorem third (h : ∀ i j k, i ≤ j → j ≤ k → Bound plain i j k) :
    Third profile face := by
  intro x y z r
  rw [cancellation,← restricted_eq r]
  apply reduce transpose12 transpose23 _ r
  intro i j k ij jk a b c ha hb hc g
  obtain ⟨la,ua⟩ := range_upper ha
  obtain ⟨lb,ub⟩ := range_upper hb
  obtain ⟨lc,uc⟩ := range_upper hc
  rw [restricted_eq (show legal a b c from ⟨la,ua,lb,ub,lc,uc,g⟩)]
  exact h i j k ij jk a b c ha hb hc g

#print axioms swaps
#print axioms third
end D4.Pin.Charge.Polynomial
