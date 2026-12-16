import CountSeedPositive
import CountOrbitCache
namespace D4.Seed
open Six Frac

variable {w d b c : ℕ} {z y : ℤ} {p : Frac}

theorem nonnegative_eval
    (rep : ∀ x a t u v r, Rep w [x,a,t,u,v,r] d c y (eval x a t u v r p.p))
    (hz : Nonnegative w d b z)
    (eq : z = y) (hw : 0 < w) (hb : Fits w b) (hc : Fits w c) :
    ∀ x a t u v r, 0 ≤ atR x a t u v r p := by
  subst y
  intro x a t u v r
  obtain ⟨val,pos,h⟩ := hz [x,a,t,u,v,r] rfl
  have heq := h.unique (rep x a t u v r) hw hb hc
  exact div_nonneg (heq ▸ pos) (Nat.cast_nonneg _)

theorem toGood
    (rep : ∀ x a t u v r, Rep w [x,a,t,u,v,r] d c y (eval x a t u v r p.p))
    (hz : Nonnegative w d b z)
    (eq : z = y) (hw : 0 < w) (hb : Fits w b) (hc : Fits w c) :
    Quartet.Orbit.Good p :=
  S4.sym4_pos (nonnegative_eval rep hz eq hw hb hc)

#print axioms toGood
end D4.Seed
