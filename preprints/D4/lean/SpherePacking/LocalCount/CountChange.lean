import CountRational

/-! Substitute a rational polynomial into one component of a sparse
    expression. Each power is multiplied once by its coefficient row. -/
namespace D4.Six.Frac

def change (k : Exp → ℕ) (clear : Exp → Exp) (x p : Frac) : Frac :=
  (total (height k p.p) fun i => x^i * ofInt (coeff k clear p.p i)).divide p.d

def first (x : Frac) := change Exp.u (fun e => {e with u:=0}) x
def second (x : Frac) := change Exp.v (fun e => {e with v:=0}) x
def third (x : Frac) := change Exp.a (fun e => {e with a:=0}) x
noncomputable section
variable (x y z u v w : ℝ)

theorem change_eq (k : Exp → ℕ) (clear : Exp → Exp) (X p : Frac) (g : Exp → ℝ)
    (rule : ∀ e, mono x y z u v w (clear e) * atR x y z u v w X ^ k e = g e) :
    atR x y z u v w (change k clear X p) = apply g p.p / p.d := by
  rw [change,divide_eq _ _ _ _ _ _ _ p.pos,total_eq]
  congr 1
  rw [← funext rule,← coeff_sum k clear (mono x y z u v w) (atR x y z u v w X)
    p.p (height k p.p) le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_eq,power_eq,ofInt_eq,mul_comm]
  rfl

theorem first_eq (X p : Frac) :
    atR x y z u v w (first X p) = atR (atR x y z u v w X) y z u v w p := by
  refine change_eq _ _ _ _ _ _ Exp.u _ _ _ _ ?_
  intro e
  simp only [mono,pow_zero]
  ring

theorem second_eq (X p : Frac) :
    atR x y z u v w (second X p) = atR x (atR x y z u v w X) z u v w p := by
  refine change_eq _ _ _ _ _ _ Exp.v _ _ _ _ ?_
  intro e
  simp only [mono,pow_zero]
  ring

theorem third_eq (X p : Frac) :
    atR x y z u v w (third X p) = atR x y (atR x y z u v w X) u v w p := by
  refine change_eq _ _ _ _ _ _ Exp.a _ _ _ _ ?_
  intro e
  simp only [mono,pow_zero]
  ring

#print axioms change_eq
#print axioms first_eq
end
end D4.Six.Frac
