import CountChange
import SpinSpan
import CreditPanels

/-! # Closed intervals for three-angle subdivision
Express each original panel as the image of [-1,1]. The Bernstein object
uses these reparametrized variables but the triangle exclusion always
uses the original cosines. -/
namespace D4.Pin.Charge.Panel
open Six Six.Frac Six.Box

def span (i : Part) : Span := ⟨↑(lo i)/40000,↑(hi i)/40000⟩
noncomputable section

lemma spans (i : Part) : -40000 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 40000 := by
  fin_cases i <;> decide

lemma valid {i : Part} {x : ℝ} (a : Inside i x) : -1 ≤ x ∧ x ≤ 1 := by
  obtain ⟨s,_,e⟩ := spans i
  obtain ⟨l,h⟩ := a
  have s' : (-40000:ℝ) ≤ lo i := by exact_mod_cast s
  have e' : (hi i:ℝ) ≤ 40000 := by exact_mod_cast e
  constructor <;> linarith

lemma hit {i : Part} {x : ℝ} (a : Inside i x) : ∃ t : ℝ, Hit (span i) x t := by
  have h : (span i).has x := by simpa [Span.has,span,Inside] using a
  have e : (lo i : ℝ) < hi i := by exact_mod_cast (spans i).2.1
  have p : ((span i).lo:ℝ) < (span i).hi := by
    simp only [span]
    push_cast
    linarith only [e]
  have u := sub_pos.mpr p
  refine ⟨(x-(span i).lo)/((span i).hi-(span i).lo),p.le,
    div_nonneg (sub_nonneg.mpr h.1) u.le,(div_le_iff₀ u).mpr (by linarith only [h.2]),?_⟩
  rw [blend]
  field_simp
  ring

#print axioms hit
end
end D4.Pin.Charge.Panel
