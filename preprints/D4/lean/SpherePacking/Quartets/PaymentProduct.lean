import PaymentFactors
import PaymentNatural

namespace D4.Seed.Form
open Six Frac

/-! Small certificates for multipliers. A compressed plan is compared
coefficient by coefficient with an expression over the original variables.
The large input is only needed after this check. -/
def matchesWeight (c d : ℕ) (l : ℤ) (r m : ℕ) (g : S4.Kind)
    (k : ℕ) (p : Plan) : Bool :=
  let q := run (weight c d l r m g)
  decide (0 < k ∧ Fits k p.mass ∧ Fits k q.mass ∧
    p.projected k 6 (degree g) 0 = q.projected k 6 (degree g) 0)

variable {xs : List ℝ} {x y z u v t : ℝ}
    {c d r m k b w s : ℕ} {l a i : ℤ} {g : S4.Kind} {p : Plan}

theorem match_eq (h : matchesWeight c d l r m g k p = true)
    (A : RepresentsInputs l r m xs x y z u v t) (hd : 0 < d) :
    p.coord xs 0 (degree g) =
      (denominator d r g:ℝ) * atR x y z u v t (g.weight c d) := by
  unfold matchesWeight at h
  rw [decide_eq_true_eq] at h
  exact (Plan.same_coord A.1 h.1 h.2.1 h.2.2.1 h.2.2.2).trans (weight_good A hd g).run

theorem pay {V : ℝ}
    (h : matchesWeight c d l r m g k p = true)
    (A : RepresentsInputs l r m xs x y z u v t) (hd : 0 < d)
    (fit : Fits w (p.mass*b)) (H : Rep w xs s b a V)
    (eq : Plan.product w 6 s b a p (degree g) = i) :
    Rep w xs (s+degree g) (p.mass*b) i
      ((denominator d r g:ℝ) * atR x y z u v t (g.weight c d) * V) := by
  have h' := Plan.product_rep (t:=degree g) p fit H
  rw [A.1,eq,match_eq h A hd] at h'
  exact h'

theorem charge {Z : ℝ} {xw : ℕ}
    (h : matchesWeight c d l r m g k p = true) (hd : 0 < d)
    (A : RepresentsInputs l r m xs x y z u v t)
    (fit : Fits w (p.mass*b)) (H : Rep xw xs s b a Z)
    (h₀ : Fits xw b)
    (eq : Plan.product w 6 s b (Unsigned.widen xw w b 6 s a) p (degree g) = i) :
    Rep w xs (s+degree g) (p.mass*b) i
      ((denominator d r g:ℝ) * atR x y z u v t (g.weight c d) * Z) := by
  have H' := Unsigned.widen_rep H h₀ w
  rw [A.1] at H'
  exact pay h A hd fit H' eq
#print axioms charge
end D4.Seed.Form
