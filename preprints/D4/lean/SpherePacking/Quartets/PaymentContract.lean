import PaymentContractOps
import PaymentShort
import PaymentAdd
import CountSeedAction

namespace D4.Seed.Plan
open Unsigned
variable {w s b t : ℕ} {xs : List ℝ} {z : ℤ} {u : ℝ}

theorem act_rep (p : Plan) (hf : Fits w (p.mass*b)) (h : Rep w xs s b z u) :
    Digits w xs (s+t) (p.mass*b) (act w xs.length s b z p t) (p.coord xs 0 t * u) := by
  induction p generalizing t with
  | term i c =>
    cases t with
    | zero =>
      simp only [act,mass,coord]
      split
      · exact lift (h.scale c)
      · rw [zero_mul]
        exact lift ((Rep.empty w xs s).weaken (Nat.zero_le _))
    | succ t =>
      simp only [act,mass,coord,zero_mul]
      exact Digits.empty _ _ _ _
  | add p q hp hq =>
    change Fits w ((p.mass+q.mass)*b) at hf
    rw [add_mul] at hf
    have a : Fits w (p.mass*b) := by unfold Fits at *; omega
    have c : Fits w (q.mass*b) := by unfold Fits at *; omega
    simp only [act,coord,mass,Nat.add_eq,add_mul]
    exact (hp a).add (hq c)
  | mul j p ih =>
    cases t with
    | zero =>
      simp only [act,mass,coord,zero_mul]
      exact Digits.empty _ _ _ _
    | succ t =>
      rw [act,coord,mul_assoc]
      exact (ih (t:=t) hf).raise hf j
  | keep m p ih =>
    simp only [act,coord,mass]
    split
    · exact ih hf
    · rw [zero_mul]
      exact Digits.empty _ _ _ _

theorem product_rep (p : Plan) (hf : Fits w (p.mass*b)) (h : Rep w xs s b z u) :
    Rep w xs (s+t) (p.mass*b) (product w xs.length s b z p t) (p.coord xs 0 t * u) :=
  (act_rep p hf h).rep

theorem same_coord {p q : Plan} {n t k : ℕ} (len : xs.length = n)
    (hw : 0 < k) (hp : Fits k p.mass) (hq : Fits k q.mass)
    (e : p.projected k n t 0 = q.projected k n t 0) :
    p.coord xs 0 t = q.coord xs 0 t := by
  subst n
  have A := projected_rep (w:=k) (xs:=xs) (d:=t) p 0
  rw [e] at A
  exact A.unique (projected_rep q 0) hw hp hq

#print axioms product_rep
#print axioms same_coord
end D4.Seed.Plan
