import PaymentAtoms
import PaymentPassStage

namespace D4.Seed
open Six Six.Frac
variable {c d r m w s b e K L : ℕ} {l a z q : ℤ}
    {x : Point} {p : Plan} {f : Atom} {U V : ℝ} {ps : List Frac}

theorem Rep.update (tst : Atom.good c d l r m f p = true)
    (hd : 0 < d) (hm : 0 < m)
    (h : Rep w (x.image l r m).list (s+f.deg) e a ((K:ℝ)*U))
    (g : Rep w (x.image l r m).list s b z ((L:ℝ)*V))
    (price : K = L*f.den d r)
    (fit : Fits w (p.mass*b))
    (eq : Plan.update w s b z a p f.deg = q) :
    Rep w (x.image l r m).list (s+f.deg) (e+p.mass*b) q
       ((K:ℝ)*(U+f.eval x c d*V)) := by
  have P := Plan.product_rep (t:=f.deg) p fit g
  rw [Atom.good_eq tst x hd hm] at P
  have t := h.add P
  rw [←eq]
  convert t using 1
  · rfl
  rw [price,Nat.cast_mul]
  ring

theorem Rep.fund (x : Point)
    (h : Rotate.Represents 384 s b a (24 * (2:ℝ)^304) (S4.sym4 (Quartet.Orbit.combine ps)))
    (fit : Fits 384 b)
    (eq : (K:ℤ) * Unsigned.widen 384 w b 6 s a = q) :
    Rep w x.list s (K*b) q ((K:ℝ)*x.price ps) :=
  ((Unsigned.widen_rep (h x.x x.y x.z x.u x.v x.t) fit w).mulNat K).eq_word eq

theorem Rep.free (w s K : ℕ) (x : Point) : Rep w x.list s 0 0 ((K:ℝ)*0) := by
  rw [mul_zero]
  exact Rep.empty _ _ _

theorem Rep.merge {xs : List ℝ} (h : Rep w xs s b z ((K:ℝ)*U))
    (g : Rep w xs s e a ((K:ℝ)*V)) (eq : z+a = q) :
    Rep w xs s (b+e) q ((K:ℝ)*(U+V)) := by
  rw [mul_add]
  exact (h.add g).eq_word eq

#print axioms Rep.update
#print axioms Rep.fund
end D4.Seed
