import RadialQSound
import RadialScalars

namespace D4.Radial.Cube
open Credit.Triple

variable {x y z t u v : ℝ} {a b c : Q} {w : ℕ}

lemma free_valid (h : a.Valid w x y z t) (g : b.Valid w x y z u)
    (k : c.Valid w x y z v) :
    (free a b c).Valid w x y z (MassData.free t u v) :=
  Q.sum_valid 16 fun i => (h.zonal (i+1)).mul
    (Q.form_valid 7 (MassData.block i) (fun j => bb_valid 6 j g) (fun j => bb_valid 6 j k))

lemma angular_valid (F : Block.Bank) (h : a.Valid w x y z t) (i j : Bool) :
    (angular F a i j).Valid w x y z
      (Block.transverse Block.double F (3/4) (3/4) i j t t 1) := by
  simp only [Block.transverse,Physical.angular_diag]
  have leg (k : ℕ) (s : Bool) (l : ℕ) :
      (Q.leg k 3 4 a s l).Valid w x y z (Block.leg k (3/4) t s l) := by
    have u := Q.leg_valid k 3 (by decide : 0 < 4) h s l
    push_cast at u
    exact u
  exact Q.sum_valid 9 fun k => ((Q.one_valid.sub (h.pow 2)).pow k).mul
    (Q.form_valid _ _ (leg k i) (leg k j))

lemma corner_valid (F : Block.Bank) (h : a.Valid w x y z t)
    (k : c.Valid w x y z v) :
    (corner F a c).Valid w x y z
      (Bits.rect v v (fun i j => Block.transverse Block.double F (3/4) (3/4) i j t t 1)) :=
  blend_valid k
    (blend_valid k (angular_valid F h false false) (angular_valid F h false true))
    (blend_valid k (angular_valid F h true false) (angular_valid F h true true))

lemma pivot_valid (h : a.Valid w x y z t) (g : b.Valid w x y z u)
    (k : c.Valid w x y z v) :
    (pivot a b c).Valid w x y z (MassData.H u v v t t 1) :=
  blend_valid g (corner_valid MassData.pivot₀ h k) (corner_valid MassData.pivot₁ h k)

noncomputable def angles (x y z : ℝ) :=
  (z^3*MassData.H (y^3) (z^3) (z^3) x x 1 + y^3*MassData.H (z^3) (y^3) (y^3) x x 1)/2

lemma corners_valid (h : a.Valid w x y z t) (g : b.Valid w x y z u)
    (k : c.Valid w x y z v) :
    (corners a b c).Valid w x y z (angles t u v) := by
  have p := ((k.pow 3).mul (pivot_valid h (g.pow 3) (k.pow 3))).add
    ((g.pow 3).mul (pivot_valid h (k.pow 3) (g.pow 3)))
  have q := p.div (by decide : 0 < 2)
  push_cast at q
  exact q

def payment (x y z : Q) :=
  blend (y^3) (blend (z^3) (bid0 x) (bid1 x)) (blend (z^3) (bid1 x) (bid2 x))

lemma pay_valid (h : a.Valid w x y z t) (g : b.Valid w x y z u)
    (k : c.Valid w x y z v) :
    (payment a b c).Valid w x y z (offer.pay t u v) :=
  blend_valid (g.pow 3)
    (blend_valid (k.pow 3) (bid0_valid h) (bid1_valid h))
    (blend_valid (k.pow 3) (bid1_valid h) (bid2_valid h))

def balance (w : ℕ) (dg corner free : Q) :=
  let x := Q.X w
  let y := Q.Y w
  let z := Q.Z w
  cap - (y^3*z^3*dg + corner + free + (allow y + allow z) -
    ((24-(y^3+z^3))*payment x y z)/(22:ℕ))

lemma balance_valid {dg corner free : Q}
    (hd : dg.Valid w x y z (Kernel.diag MassData.massBank Spin.Sparse.table14 x))
    (hp : corner.Valid w x y z (angles x y z))
    (hf : free.Valid w x y z (MassData.free x y z)) :
    (balance w dg corner free).Valid w x y z (Costs.m2 - offer.line x y z) := by
  have hy := Q.y_valid (x:=x) (y:=y) (z:=z) (w:=w)
  have hz := Q.z_valid (x:=x) (y:=y) (z:=z) (w:=w)
  have u := (((((hy.pow 3).mul (hz.pow 3)).mul hd).add hp).add hf).add
    ((allow_valid hy).add (allow_valid hz))
  have p := (((Q.num_valid 24).sub ((hy.pow 3).add (hz.pow 3))).mul
    (pay_valid Q.x_valid hy hz)).div (by decide : 0 < 22)
  push_cast at p
  exact cap_valid.sub (u.sub p)

#print axioms balance_valid
#print axioms corners_valid
#print axioms free_valid
end D4.Radial.Cube
