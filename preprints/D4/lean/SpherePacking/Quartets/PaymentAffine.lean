import PaymentPortfolio
import SieveAffine

/-!
# Affine transformation of the entire correction

The fixed edge coordinate X runs from -1 to 1. The Gram polynomials use
a second affine coordinate y. All multipliers are already combined in
y, so there is one six-axis transformation per correction. The positive
integer G allows cancellation in the three substitution parameters.
-/
namespace D4.Seed
open Six Six.Frac
noncomputable section
set_option exponentiation.threshold 1024
variable {c d m r w t b G M H : ℕ} {l L R z a : ℤ} {x : Point} {V : ℝ}

structure Relates (c d : ℕ) (l : ℤ) (r m : ℕ) (L R : ℤ) (M G : ℕ) : Prop where
  dpos : 0 < d
  mpos : 0 < m
  gpos : 0 < G
  m' : G*M = 2*d*m
  l' : (G:ℤ)*L = 2*d*l + ((c:ℤ)-d)*r
  r' : (G:ℤ)*R = (c+(d:ℤ))*r

theorem Relates.coordinate (h : Relates c d l r m L R M G) (x : ℝ) :
    (M:ℝ) * Form.image l r m x = (L:ℝ) + R*Short.unit ((c:ℝ)/d) x := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast h.dpos
  have pm : 0 < (m:ℝ) := by exact_mod_cast h.mpos
  have pg : 0 < (G:ℝ) := by exact_mod_cast h.gpos
  have he : (G:ℝ)*M = 2*d*m := by exact_mod_cast h.m'
  have hl : (G:ℝ)*L = 2*d*l + ((c:ℝ)-d)*r := by exact_mod_cast h.l'
  have hr : (G:ℝ)*R = (c+(d:ℝ))*r := by exact_mod_cast h.r'
  apply mul_left_cancel₀ pg.ne'
  rw [←mul_assoc,he,mul_add,←mul_assoc (G:ℝ),hl,hr,Form.image,Short.unit,
    show (c:ℝ)/d + 1 = (c+d)/d by field_simp]
  field_simp
  ring

theorem Rep.translate
    (rel : Relates c d l r m L R M G)
    (h : Rep w (x.image l r m).list 16 b z ((H:ℝ)*V))
    (hp : 0 < M) (hr : 2*(L.natAbs+R.natAbs) ≤ 3*M)
    (hw : 0 < w) (hf : Fits w (b*(2*M)^16*4^6))
    (eq : Seed.affine w b 16 L R M z = a) :
    Rep w (x.list.map (Short.unit ((c:ℝ)/d))) 16 (b*(2*M)^16*4^6) a
      (((M^16*H*(24*2^304):ℕ):ℝ)*(V/(24*(2:ℝ)^304))) := by
  have g := Rep.affine (x₁:=Form.image l r m x.x) (x₂:=Form.image l r m x.y)
    (x₃:=Form.image l r m x.z) (x₄:=Form.image l r m x.u)
    (x₅:=Form.image l r m x.v) (x₆:=Form.image l r m x.t) h hp hr
    (rel.coordinate _) (rel.coordinate _) (rel.coordinate _) (rel.coordinate _)
    (rel.coordinate _) (rel.coordinate _) hw hf
  rw [eq] at g
  convert g using 1
  · rfl
  push_cast
  ring

theorem Rep.just_scale
    (rel : Relates c d l r m 0 1 1 G)
    (h : Rep w (x.image l r m).list 16 b z ((H:ℝ)*V)) :
    Rep w (x.list.map (Short.unit ((c:ℝ)/d))) 16 b z
      (((H*(24*2^304):ℕ):ℝ)*(V/(24*(2:ℝ)^304))) := by
  have f : Form.image l r m = Short.unit ((c:ℝ)/d) := by
    funext u
    simpa using rel.coordinate u
  unfold Point.image Point.map Point.list at h
  rw [f] at h
  convert h using 1
  · rfl
  push_cast
  ring

#print axioms Rep.translate
#print axioms Rep.just_scale
end
end D4.Seed
