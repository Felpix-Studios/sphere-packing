import CountFaces
import CountRational

/-!
# Permuting quartet observations

The adjacent transpositions (12), (23), (34) of the four sites act on
the edges in order 12,13,14,23,24,34. Each preserves the entire closed
Shape predicate, including every elementary sign and the determinant.
-/
namespace D4.S4
open Six Frac

def s12 := transform (fun e => ⟨e.u,e.b,e.c,e.v,e.a,e.d⟩)
def s23 := transform (fun e => ⟨e.v,e.u,e.a,e.b,e.d,e.c⟩)
def s34 := transform (fun e => ⟨e.u,e.a,e.v,e.c,e.b,e.d⟩)

noncomputable section
open Physical D4.Tuple
set_option maxHeartbeats 600000

theorem s12_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (s12 p) = atR x u v y z w p := by
  apply transform_eq
  intro e
  simp only [mono]
  ring

theorem s23_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (s23 p) = atR y x z u w v p := by
  apply transform_eq
  intro e
  simp only [mono]
  ring

theorem s34_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (s34 p) = atR x z y v u w p := by
  apply transform_eq
  intro e
  simp only [mono]
  ring

theorem elem_perm {l m : List ℝ} (p : l.Perm m) (k : ℕ) :
    elementary l k = elementary m k := by
  induction p generalizing k with
  | nil => rfl
  | cons x h ih => cases k <;> simp only [elementary,ih]
  | swap x y l =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> simp only [elementary,show elementary l 0 = 1 by cases l <;> simp [elementary]] <;> ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

lemma swapXY (x y z : ℝ) : det₃ y x z = det₃ x y z := by unfold det₃; ring
lemma swapYZ (x y z : ℝ) : det₃ x z y = det₃ x y z := by unfold det₃; ring

variable {a x y z u v w : ℝ}

theorem permute {X Y Z U V W : ℝ} (h : Shape a x y z u v w)
    (p : [X,Y,Z,U,V,W].Perm [x,y,z,u,v,w])
    (m : (minors X Y Z U V W).Perm (minors x y z u v w))
    (d : det₄ X Y Z U V W = det₄ x y z u v w) :
    Shape a X Y Z U V W where
  left r hr := h.left r (p.mem_iff.mp hr)
  right r hr := h.right r (p.mem_iff.mp hr)
  edges k := by rw [elem_perm (p.map (capSlack a))]; exact h.edges k
  minors k := by rw [elem_perm m]; exact h.minors k
  det := by rw [d]; exact h.det

theorem swap12 (h : Shape a x y z u v w) : Shape a x u v y z w := by
  apply permute h
  · exact (List.perm_append_comm_assoc [u,v] [y,z] [w]).cons x
  · unfold minors
    rw [swapYZ x y u,swapYZ x z v]
    exact ((List.Perm.swap _ _ []).cons _).cons _
  · unfold det₄; ring

theorem swap23 (h : Shape a x y z u v w) : Shape a y x z u w v := by
  apply permute h
  · exact (List.Perm.swap x y [z,u,w,v]).trans
      (((List.Perm.swap v w []).cons u).cons z |>.cons y |>.cons x)
  · unfold minors
    rw [swapXY x y u,swapYZ u v w]
    exact (List.Perm.swap _ _ [_]).cons _
  · unfold det₄; ring

theorem swap34 (h : Shape a x y z u v w) : Shape a x z y v u w := by
  apply permute h
  · exact ((List.Perm.swap y z [v,u,w]).trans
      (((List.Perm.swap u v [w]).cons z).cons y)).cons x
  · unfold minors
    rw [swapXY y z w,swapXY u v w]
    exact List.Perm.swap _ _ [_,_]
  · unfold det₄; ring

#print axioms swap12
#print axioms swap23
#print axioms swap34
end
end D4.S4
