import CountRational
import CreditS4
import CreditSymmetric

/-! Candidate coefficients must agree with the entire integer Gram
    contraction, after choosing a representative for each S4 orbit.
    Failed parses cannot justify nonnegativity. -/

namespace D4.Quartet.Orbit
open Six Frac

def combine (ps : List Frac) := ps.foldr (·+·) 0

noncomputable section

def Good (p : Frac) := ∀ x y z u v w : ℝ, 0 ≤ atR x y z u v w (S4.sym4 p)
def All (ps : List Frac) := ∀ p ∈ ps, Good p

theorem nil : All [] := by simp [All]
theorem cons {p : Frac} {ps : List Frac} (a : Good p) (h : All ps) : All (p :: ps) := by
  simp only [All,List.forall_mem_cons] at *
  exact ⟨a,h⟩

theorem combine_pos {ps : List Frac} (h : All ps) : Good (combine ps) := by
  induction ps with
  | nil =>
    apply S4.sym4_pos
    intro x y z u v w
    simp [combine,num_eq]
  | cons p ps ih =>
    simp only [All,List.forall_mem_cons] at h
    intro x y z u v w
    refine le_trans (add_nonneg (h.1 x y z u v w) (ih h.2 x y z u v w)) (le_of_eq ?_)
    change _ = atR x y z u v w (S4.sym4 (p + combine ps))
    simp only [S4.sym4_eq,S4.avg3_eq,S4.avg2_eq,add_eq]
    ring

#print axioms combine_pos
end
end D4.Quartet.Orbit
