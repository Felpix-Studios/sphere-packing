import WordSquareParts
import WordSquareSound

/-! Certification can use several independently checked batches. -/
namespace D4.Credit.Triple.Squares
variable {w : ℕ} {ps : List Packed} {s r : Packed}

def Nonnegative : List Packed → Prop
  | [] => True
  | p::ps => p.Nonnegative ∧ Nonnegative ps

lemma positive_sum (h : Nonnegative ps) (w : ℕ) (x y z : ℝ) :
    ∃ v, (sumPacked w ps).Valid w x y z v ∧ 0 ≤ v := by
  induction ps with
  | nil => exact ⟨0,Q.zero_valid,le_rfl⟩
  | cons p ps ih =>
    rw [Nonnegative] at h
    obtain ⟨v,g,hv⟩ := ih h.2
    exact ⟨_, p.validXYZ.add g, add_nonneg (h.1 x y z) hv⟩

theorem join (h : Nonnegative ps) (ok : compare w ps s = true) : s.Nonnegative := by
  intro x y z
  obtain ⟨v,g,hv⟩ := positive_sum h w x y z
  rwa [← g.unique s.validXYZ ok]

theorem symm (h : s.Nonnegative) (ok : sixfold w s r = true) : r.Nonnegative := by
  intro x y z
  have a := s.validXYZ (w:=w) (x:=x) (y:=y) (z:=z)
  have b := a.add (s.valid ⟨1,0,0⟩ ⟨0,0,1⟩ ⟨0,1,0⟩)
  have c := b.add (s.valid ⟨0,1,0⟩ ⟨1,0,0⟩ ⟨0,0,1⟩)
  have d := c.add (s.valid ⟨0,1,0⟩ ⟨0,0,1⟩ ⟨1,0,0⟩)
  have e := d.add (s.valid ⟨0,0,1⟩ ⟨1,0,0⟩ ⟨0,1,0⟩)
  have f := e.add (s.valid ⟨0,0,1⟩ ⟨0,1,0⟩ ⟨1,0,0⟩)
  rw [← f.unique r.validXYZ ok]
  repeat' first | exact h _ _ _ | apply add_nonneg

#print axioms join
#print axioms symm
end D4.Credit.Triple.Squares
