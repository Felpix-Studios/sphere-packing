import PaymentFastSwap
import PaymentAdd
import PaymentNaturalOps
import PaymentSym

/-!
# Integral representation of the symmetrization operator

A word with variables in edge order 12,13,14,23,24,34 represents
24 times the average after applying `total`. The proof uses only
the three adjacent site transpositions and integer addition.
-/
namespace D4.Seed.Unsigned
open Six Frac
variable {w d b : ℕ} {z : ℕ} {x y t u v r a k : ℝ} {p : Frac}

theorem rel12_rep (hb : Fits w b)
    (h : Digits w [x,u,v,y,t,r] d b z a) :
    Digits w [x,y,t,u,v,r] d b (rel12 w d z) a := by
  have h1 := adjacent_rep hb [x,u] (xs:=[t,r]) (x:=v) (y:=y) h
  have h2 := adjacent_rep hb [x] (xs:=[v,t,r]) (x:=u) (y:=y) h1
  have h3 := adjacent_rep hb [x,y,u] (xs:=[r]) (x:=v) (y:=t) h2
  exact adjacent_rep hb [x,y] (xs:=[v,r]) (x:=u) (y:=t) h3

theorem rel23_rep (hb : Fits w b)
    (h : Digits w [y,x,t,u,r,v] d b z a) :
    Digits w [x,y,t,u,v,r] d b (rel23 w d z) a := by
  have h1 := adjacent_rep hb [y,x,t,u] (xs:=[]) (x:=r) (y:=v) h
  exact adjacent_rep hb [] (xs:=[t,u,v,r]) (x:=y) (y:=x) h1

theorem rel34_rep (hb : Fits w b)
    (h : Digits w [x,t,y,v,u,r] d b z a) :
    Digits w [x,y,t,u,v,r] d b (rel34 w d z) a := by
  have h1 := adjacent_rep hb [x,t,y] (xs:=[r]) (x:=v) (y:=u) h
  exact adjacent_rep hb [x] (xs:=[u,v,r]) (x:=t) (y:=y) h1

def Represents (w d b : ℕ) (z : ℕ) (k : ℝ) (p : Frac) : Prop :=
  ∀ x y t u v r : ℝ, Digits w [x,y,t,u,v,r] d b z (k * atR x y t u v r p)

theorem two_rep (hb : Fits w b)
    (h : Represents w d b z k p) :
    Represents w d (2*b) (two w d z) (2*k) (S4.avg2 p) := by
  intro x y t u v r
  rw [S4.avg2_eq, two_mul]
  convert (h x y t u v r).add (rel12_rep hb (h x u v y t r)) using 1
  · rfl
  ring

theorem six_rep (hb : Fits w (2*b))
    (h : Represents w d b z k p) :
    Represents w d (6*b) (six w d z) (6*k) (S4.avg3 p) := by
  intro x y t u v r
  have h2 := two_rep (show Fits w b by unfold Fits at *; omega) h
  rw [S4.avg3_eq]
  convert ((h2 x y t u v r).add (rel23_rep hb (h2 y x t u r v))).add
    (rel12_rep hb (rel23_rep hb (h2 u x v y r t))) using 1
  · omega
  · rfl
  ring

theorem total_rep (hb : Fits w (6*b))
    (h : Represents w d b z k p) :
    Represents w d (24*b) (total w d z) (24*k) (S4.sym4 p) := by
  intro x y t u v r
  have h6 := six_rep (show Fits w (2*b) by unfold Fits at *; omega) h
  rw [S4.sym4_eq]
  convert (((h6 x y t u v r).add (rel34_rep hb (h6 x t y v u r))).add
    (rel23_rep hb (rel34_rep hb (h6 y t x r u v)))).add
    (rel12_rep hb (rel23_rep hb (rel34_rep hb (h6 u v x r y t)))) using 1
  · omega
  · rfl
  ring


theorem sym_rep {z : ℤ} (hb : Fits w (6*b))
    (h : Rotate.Represents w d b z k p) :
    Rotate.Represents w d (24*b) (sym w b d z) (24*k) (S4.sym4 p) := by
  have he : Represents w d b (enc w b 6 d z) k p := fun x y t u v r =>
    lift (h x y t u v r)
  intro x y t u v r
  exact (total_rep hb he x y t u v r).rep

#print axioms sym_rep
end D4.Seed.Unsigned
