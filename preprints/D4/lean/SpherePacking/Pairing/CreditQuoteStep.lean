import CreditQuoteOps
import PaymentLinear
import CreditShape

namespace D4.Seed
open MatchPrice D4.Pin.Charge.Quartet
variable {w b d : ℕ} {X x y z u v t V : ℝ} {a q : ℤ}

theorem Rep.twice (h : Rep w [x,y,z,u,v,t] d b a V)
    (hf : Fits w b) (eq : MatchPrice.twice w b d a = q) :
    Rep w [x,y,z,u,v,t] (d+2) b q V :=
  (h.up hf rfl).up hf eq

theorem Rep.atAxis (h : Rep w [x,y,z,u,v,t] d b a V)
    (hf : Fits w b) (j : ℕ) (e : var [x,y,z,u,v,t] j = X) :
    Rep w [x,y,z,u,v,t] (d+1) b (bumpAt w b d j a) (X*V) := by
  rw [←e]
  exact ((Unsigned.lift h).raise hf j).rep

theorem Rep.edgeStep (h : Rep w [x,y,z,u,v,t] d b a V)
    (m j : ℕ) (e : var [x,y,z,u,v,t] j = X)
    (hf : Fits w ((5200+m)*b))
    (eq : MatchPrice.edge w b d m j a = q) :
    Rep w [x,y,z,u,v,t] (d+2) ((5200+m)*b) q (2600*(slack X + m*gap)*V) := by
  have base : Fits w b := by
    unfold Fits at *
    have : b ≤ (5200+m)*b := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have mid : Fits w ((2600+m)*b) := by
    unfold Fits at *
    have := Nat.mul_le_mul_right b (show 2600+m ≤ 5200+m by omega)
    omega
  have t₀ := h.atAxis base j e
  have t₁ := ((h.up base rfl).mulNat (1300+m)).add (t₀.scale (-1300))
  have f : (1300+m)*b + (-1300:ℤ).natAbs*b = (2600+m)*b := by norm_num; ring
  rw [f] at t₁
  have t₂ := (t₁.up mid rfl).add ((t₀.atAxis base j e).scale (-2600))
  rw [←eq]
  change Rep w _ _ _ ((_ : ℤ) + _) _
  convert t₂ using 1
  · norm_num
    ring
  · rfl
  · unfold slack Physical.capSlack gap
    push_cast
    ring

#print axioms Rep.twice
#print axioms Rep.edgeStep
end D4.Seed
