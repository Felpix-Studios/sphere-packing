import SieveAffine
import PaymentPair
import CountFloor

/-! The geometric unit interval and the exact disjoint-pair denominator. -/
namespace D4.Quartet.PairMap
open Seed Six Six.Frac Kernel.Fold

theorem coordinate (c d : ℕ) (hd : 0 < d) (x : ℝ) :
    ((2*d:ℕ):ℝ)*x =
      (((c:ℤ)-d:ℤ):ℝ) + (((c:ℤ)+d:ℤ):ℝ)*Short.unit ((c:ℝ)/d) x := by
  have h₁ : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₂ : 0 < (c:ℝ) / d + 1 := by positivity
  rw [Short.unit]
  push_cast
  field_simp
  ring

theorem factor (d : ℕ) (v : ℝ) :
    ((2*d:ℕ):ℝ)^16 * (((denom false false:ℕ):ℝ)/2 * v) =
      (((2*d)^16*2029052025*2^191:ℕ):ℝ)*v := by
  rw [show denom false false = 2029052025*2^192 by decide +kernel]
  push_cast
  ring

theorem certified {x y z u v t : ℝ} {p : Poly} {q a e : ℤ}
    (c d w : ℕ) (hd : 0 < d) (hc : c ≤ d) (hw : 0 < w)
    (fit : Fits w (3*2^240*(4*d)^16*4^6))
    (h : Rep 256 [x,y,z,u,v,t] 16 (3*2^240) q
      (((denom false false:ℕ):ℝ)/2 * atR x y z u v t (Formula.kfour p)))
    (wide : Unsigned.widen 256 w (3*2^240) 6 16 q = a)
    (axis : affine w (3*2^240) 16 ((c:ℤ)-d) ((c:ℤ)+d) (2*d) a = e) :
    Rep w ([x,y,z,u,v,t].map (Short.unit ((c:ℝ)/d))) 16 (3*2^240*(4*d)^16*4^6) e
      ((((2*d)^16*2029052025*2^191:ℕ):ℝ)*atR x y z u v t (Formula.kfour p)) := by
  have price : 2*(((c:ℤ)-d).natAbs+((c:ℤ)+d).natAbs) ≤ 3*(2*d) := by omega
  have eq : 2*(2*d) = 4*d := by omega
  have cap : Fits w (3*2^240*(2*(2*d))^16*4^6) := by rwa [eq]
  have h₀ := Unsigned.widen_rep h (by decide +kernel) w
  change Rep w _ 16 _ (Unsigned.widen 256 w (3*2^240) 6 16 q) _ at h₀
  rw [wide] at h₀
  have g := h₀.affine (by omega) price
    (coordinate c d hd x) (coordinate c d hd y) (coordinate c d hd z)
    (coordinate c d hd u) (coordinate c d hd v) (coordinate c d hd t) hw cap
  rw [axis,eq,factor] at g
  exact g

#print axioms coordinate
#print axioms factor
#print axioms certified
end D4.Quartet.PairMap
