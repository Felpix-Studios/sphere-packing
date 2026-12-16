import CreditSymmetric
import CountSeedRep

/-!
# Integral representation of the symmetrization operator

A word with variables in edge order 12,13,14,23,24,34 represents
24 times the average after applying `total`. The proof uses only
the three adjacent site transpositions and integer addition.
-/
namespace D4.Seed.Rotate
open Six Frac
variable {w d b : ℕ} {z : ℤ} {x y t u v r a k : ℝ} {p : Frac}

def Represents (w d b : ℕ) (z : ℤ) (k : ℝ) (p : Frac) : Prop :=
  ∀ x y t u v r : ℝ, Rep w [x,y,t,u,v,r] d b z (k * atR x y t u v r p)

theorem raw_rep
    (h : ∀ x y t u v r : ℝ, Rep w [x,y,t,u,v,r] d b z (eval x y t u v r p.p)) :
    Represents w d b z (p.d:ℝ) p := by
  intro x y t u v r
  have hn : (p.d:ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  rw [atR, mul_div_cancel₀ _ hn]
  apply h

#print axioms raw_rep
end D4.Seed.Rotate
