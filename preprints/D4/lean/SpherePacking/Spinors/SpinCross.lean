import SpinHorner

/-!
# Composition in six real cosines

Four crossed entries come from the two sums and differences of vectors.
The order is 11,21,12,22. No relation among the six inputs is required.
-/

namespace D4.Six

def crossWith (A B C D : Poly) : Poly → Poly :=
  axis Exp.a (fun e => {e with a:=0}) A
    (axis Exp.b (fun e => {e with b:=0}) B
      (axis Exp.c (fun e => {e with c:=0}) C
        (axis Exp.d (fun e => {e with d:=0}) D id)))

def cross : Poly → Poly :=
  crossWith
    (addAll [X2,X3,X4,X5])
    (addAll [X2,X3,scale (-1) X4,scale (-1) X5])
    (addAll [X2,scale (-1) X3,X4,scale (-1) X5])
    (addAll [X2,scale (-1) X3,scale (-1) X4,X5])

noncomputable section
variable (u v a b c d : ℝ)

theorem eval_crossWith (A B C D : Poly) (p : Poly) :
    eval u v a b c d (crossWith A B C D p) =
      eval u v (eval u v a b c d A) (eval u v a b c d B)
        (eval u v a b c d C) (eval u v a b c d D) p := by
  unfold crossWith
  refine eval_axis_at _ _ _ _ _ _ _ _ _ _
    (mono u v a (eval u v a b c d B) (eval u v a b c d C) (eval u v a b c d D))
    _ ?_ ?_ p
  · intro q
    refine eval_axis_at _ _ _ _ _ _ _ _ _ _
      (mono u v a b (eval u v a b c d C) (eval u v a b c d D)) _ ?_ ?_ q
    · intro r
      refine eval_axis_at _ _ _ _ _ _ _ _ _ _
        (mono u v a b c (eval u v a b c d D)) _ ?_ ?_ r
      · intro s
        refine eval_axis_at _ _ _ _ _ _ _ _ _ _
          (mono u v a b c d) _ (fun _ => rfl) ?_ s
        intro i
        simp [mono]
      · intro i
        simp only [mono,pow_zero]
        ring
    · intro i
      simp only [mono,pow_zero]
      ring
  · intro i
    simp only [mono,pow_zero]
    ring

theorem eval_cross (p : Poly) :
    eval u v a b c d (cross p) =
      eval u v (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d) p := by
  rw [cross,eval_crossWith]
  simp only [eval_all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    eval_X2,eval_X3,eval_X4,eval_X5,eval_num,Int.cast_neg,Int.cast_one]
  congr 1 <;> ring

#print axioms eval_cross
end
end D4.Six
