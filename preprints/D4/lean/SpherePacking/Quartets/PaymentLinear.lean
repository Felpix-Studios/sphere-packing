import PaymentLinearStage
import PaymentShort
import CreditS4
import CreditSum

namespace D4.Seed
open Six Frac Pin.Charge

variable {w b d N C E c k : ℕ} {V x y z u v t : ℝ} {a q : ℤ} {xs : List ℝ}

theorem Rep.up (h : Rep w [x,y,z,u,v,t] d b a V)
    (hf : Fits w b) (eq : Unsigned.up w b d a = q) :
    Rep w [x,y,z,u,v,t] (d+1) b q V := by
  have p := ((Unsigned.lift h).raise hf 6).rep
  rw [←eq]
  change Rep w _ _ _ _ (1 * V) at p
  rwa [one_mul] at p

theorem Rep.eq_word (h : Rep w xs d b a V) (eq : a = q) : Rep w xs d b q V := eq ▸ h

theorem Rep.mulNat (h : Rep w xs d b a V) (c : ℕ) :
    Rep w xs d (c*b) ((c:ℤ) * a) ((c:ℝ)*V) := by
  simpa only [Int.natAbs_natCast,Int.cast_natCast] using h.scale (c:ℤ)

theorem Rep.credit {p : Frac} {g : S4.Kind}
    (h : Rep w [x,y,z,u,v,t] d b a
        ((E:ℝ) * atR x y z u v t (g.weight c k) *
          (24*p.d * atR x y z u v t (S4.sym4 p))))
    (price : C*E*(24*p.d)*1000000000000000^2 = N*931686048952910^2) :
    Rep w [x,y,z,u,v,t] d (C*b) ((C:ℤ)*a)
      ((N:ℝ)*alpha*atR x y z u v t (S4.part g c k p)) := by
  have cost : (C:ℝ)*E*(24*p.d) = (N:ℝ)*alpha := by
    unfold alpha
    rw [div_pow,←mul_div_assoc,eq_div_iff (by norm_num)]
    exact_mod_cast price
  rw [S4.part,S4.multiply_eq,←cost]
  convert h.mulNat C using 1
  ring

theorem Rep.pairPrice (h : Rep w xs d b a ((E:ℝ)/2*V)) (price : C*E = 2*N) :
    Rep w xs d (C*b) ((C:ℤ)*a) ((N:ℝ)*V) := by
  have cost : (C:ℝ)*E = 2*(N:ℝ) := by exact_mod_cast price
  convert h.mulNat C using 1
  rw [←mul_assoc,←mul_div_assoc,cost]
  ring

#print axioms Rep.up
#print axioms Rep.credit
#print axioms Rep.pairPrice
end D4.Seed
