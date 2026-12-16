import CountRational
import CountFaces

/-! Substitutions used for the pure, marked and labelled signs. The
    three-variable face is evaluated once and relabelled explicitly.
    Averaging is used on every incident triple. -/
namespace D4.Formula
open Six Frac

def X : Exp := ⟨1,0,0,0,0,0⟩
def Y : Exp := ⟨0,1,0,0,0,0⟩
def Z : Exp := ⟨0,0,1,0,0,0⟩
def U : Exp := ⟨0,0,0,1,0,0⟩
def V : Exp := ⟨0,0,0,0,1,0⟩
def W : Exp := ⟨0,0,0,0,0,1⟩
def copies (n : ℕ) (e : Exp) : Exp :=
  ⟨e.u*n,e.v*n,e.a*n,e.b*n,e.c*n,e.d*n⟩

def tri (i j k : Exp) (p : Frac) : Frac :=
  transform (fun e => ((copies e.u i).plus (copies e.v j)).plus (copies e.a k)) p

def sym₃ (p : Frac) : Frac :=
  (tri X Y Z p + tri Y X Z p + (tri X Z Y p + tri Z X Y p) +
    (tri Y Z X p + tri Z Y X p)).divide 6

def faces (p : Frac) : Frac :=
  let m := sym₃ p
  tri X Y U m + tri X Z V m + tri Y Z W m + tri U V W m

noncomputable section
variable (x y z u v w : ℝ)

def face (p : Frac) (x y z : ℝ) := atR x y z 1 1 1 p

lemma copies_eq (n : ℕ) (i : Exp) :
    mono x y z u v w (copies n i) = mono x y z u v w i ^ n := by
  simp only [mono,copies,pow_mul,mul_pow]

theorem tri_eq (i j k : Exp) (p : Frac) :
    atR x y z u v w (tri i j k p) =
    face p (mono x y z u v w i) (mono x y z u v w j) (mono x y z u v w k) := by
  rw [tri,face]
  apply transform_eq
  intro e
  rw [mono_plus,mono_plus,copies_eq,copies_eq,copies_eq]
  simp [mono]

lemma x_eq : mono x y z u v w X = x := by simp [mono,X]
lemma y_eq : mono x y z u v w Y = y := by simp [mono,Y]
lemma z_eq : mono x y z u v w Z = z := by simp [mono,Z]
lemma u_eq : mono x y z u v w U = u := by simp [mono,U]
lemma v_eq : mono x y z u v w V = v := by simp [mono,V]
lemma w_eq : mono x y z u v w W = w := by simp [mono,W]
theorem sym₃_eq (p : Frac) :
    atR x y z u v w (sym₃ p) = D4.Tuple.mean (face p) x y z := by
  simp only [sym₃,divide_eq _ _ _ _ _ _ _ (by decide : 0 < 6),
    add_eq,tri_eq,x_eq,y_eq,z_eq,D4.Tuple.mean]
  push_cast
  ring

theorem faces_eq (p : Frac) :
    atR x y z u v w (faces p) = D4.Tuple.boundary (face p) x y z u v w := by
  have r (a b c : ℝ) : face (sym₃ p) a b c = D4.Tuple.mean (face p) a b c :=
    sym₃_eq _ _ _ _ _ _ _
  simp only [faces,add_eq,tri_eq,x_eq,y_eq,z_eq,u_eq,v_eq,w_eq,r,D4.Tuple.boundary]

#print axioms tri_eq
#print axioms sym₃_eq
#print axioms faces_eq
end
end D4.Formula
