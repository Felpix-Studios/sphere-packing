import CreditSum
import CountFaces

/-!
# Shape restrictions for the fourth-order charge

Recover the four individual triangle signs from their elementary
symmetric functions. The two near-endpoint exclusions use the same
principal-minor inequality and include both interval endpoints.
-/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Physical
set_option maxHeartbeats 500000

def width : ℝ := 1/3800
def gap : ℝ := 1/2600
def slack (x : ℝ) := capSlack (1/2) x
def excess (x : ℝ) := max 0 (x-1/2)
def neg (x : ℝ) := |x+1| ≤ width
def pos (x : ℝ) := |x-1/2| ≤ width

theorem factors {a b c d : ℝ} (h : ∀ n, 0 ≤ elementary [a,b,c,d] n) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  have e (x : ℝ) (hx : 0 < x) : 0 < (x+a)*(x+b)*(x+c)*(x+d) := by
    have hp := add_pos_of_pos_of_nonneg (pow_pos hx 4)
      (add_nonneg (mul_nonneg (pow_pos hx 3).le (h 1))
        (add_nonneg (mul_nonneg (pow_pos hx 2).le (h 2))
          (add_nonneg (mul_nonneg hx.le (h 3)) (h 4))))
    simp [elementary] at hp
    linarith only [hp]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    simpa using e (-a) (neg_pos.mpr h)
  · by_contra! h
    simpa using e (-b) (neg_pos.mpr h)
  · by_contra! h
    simpa using e (-c) (neg_pos.mpr h)
  · by_contra! h
    simpa using e (-d) (neg_pos.mpr h)

theorem minors_nonneg {x y z u v w : ℝ} (h : Tuple.Shape upper x y z u v w) :
    0 ≤ det₃ x y u ∧ 0 ≤ det₃ x z v ∧ 0 ≤ det₃ y z w ∧ 0 ≤ det₃ u v w :=
  factors h.minors

theorem proj {x y z : ℝ} (l : -1 ≤ x) (u : x ≤ upper) (d : 0 ≤ det₃ x y z) :
    (y+z)^2 ≤ 2*(1+x) := by
  have t : 0 < 1-x := by unfold upper at u; linarith
  apply le_of_mul_le_mul_left _ t
  unfold det₃ at d
  nlinarith only [d,mul_nonneg (show 0 ≤ 1+x by linarith only [l]) (sq_nonneg (y-z))]

theorem negneg {x y z : ℝ} (l : -1 ≤ x) (u : x ≤ upper)
    (d : 0 ≤ det₃ x y z) (a : neg y) (b : neg z) : False := by
  have p := proj l u d
  unfold upper at u
  have l₁ := (abs_le.mp a).2
  have l₂ := (abs_le.mp b).2
  unfold width at l₁ l₂
  nlinarith only [p,u,sq_nonneg (y+z+2),l₁,l₂]

theorem negpospos {x y z : ℝ} (l : -1 ≤ x) (u : x ≤ upper)
    (d : 0 ≤ det₃ x y z) (a : neg x) (b : pos y) (c : pos z) : False := by
  have p := proj l u d
  have l₁ := (abs_le.mp a).2
  have l₂ := (abs_le.mp b).1
  have l₃ := (abs_le.mp c).1
  unfold width at l₁ l₂ l₃
  nlinarith only [p,sq_nonneg (y+z-1),l₁,l₂,l₃]

theorem portions {x : ℝ} (l : -1 ≤ x) (u : x ≤ upper) (t : slack x ≤ gap) :
    neg x ∨ pos x := by
  unfold neg pos width
  unfold upper at u
  unfold slack capSlack gap at t
  rw [abs_le,abs_le]
  by_cases b : x+1 ≤ 1/3800
  · exact Or.inl ⟨by linarith,b⟩
  right
  refine ⟨?_,by linarith⟩
  by_contra! q
  nlinarith only [t,mul_pos (sub_pos.mpr (lt_of_not_ge b)) (sub_pos.mpr q)]

theorem high_cost {x : ℝ} (l : -1 ≤ x) (u : x ≤ upper) :
    -(1501/1000) * excess x ≤ slack x := by
  unfold excess slack capSlack
  unfold upper at u
  rcases le_total x (1/2) with e|e
  · rw [max_eq_left (by linarith),mul_zero]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr e)
  rw [max_eq_right (sub_nonneg.mpr e)]
  nlinarith only [mul_nonneg (show 0 ≤ 1501/1000-(1+x) by linarith only [u]) (sub_nonneg.mpr e)]

theorem slack_bounds {x : ℝ} (l : -1 ≤ x) (u : x ≤ upper) :
    -gap/10 ≤ slack x ∧ slack x ≤ 9/16 := by
  have h := high_cost l u
  have e : excess x ≤ 1/40000 := by unfold excess; unfold upper at u; exact max_le (by norm_num) (by linarith)
  constructor
  · unfold gap
    linarith only [e,h]
  · unfold slack capSlack
    nlinarith only [sq_nonneg (x+1/4)]

#print axioms minors_nonneg
#print axioms negneg
#print axioms negpospos
#print axioms portions
#print axioms slack_bounds
end D4.Pin.Charge.Quartet
