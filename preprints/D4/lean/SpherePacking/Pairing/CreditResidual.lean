import CreditPartition
import SpinLiteralMatch
import CreditS4
import CountComponents

/-! The packed remainder is bounded at the real point by the settlement
proof. The disjoint spin identity is the only expansion premise. -/
namespace D4.Pin.Charge.Quartet
open Six Six.Frac Finset
set_option maxHeartbeats 600000

noncomputable def disjoint := Formula.kfour Kernel.SpinLiteral.Match.pair
def rescale (p : Frac) := (times ((931686048952910:ℤ)^2) p).divide (1000000000000000^2)
def edgeSum (A : ℕ → Frac) :=
  total 6 fun j => S4.part (.es (j+1)) 1 2 (A j)
noncomputable def residual (A : ℕ → Frac) (R : Frac) := disjoint + rescale (R + edgeSum A)
noncomputable section
variable {s : Points} (A : ℕ → Frac) (R : Frac)

theorem disjoint_eq (s : Points)
    (hp : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false) :
    observe s disjoint = Kernel.four profile.L profile.T s.x s.y s.z s.u s.v s.w :=
  Formula.kfour_eq _ _ _ _ _ _ hp

theorem rescale_eq (s : Points) :
    observe s (rescale R) = alpha * observe s R := by
  rw [observe,rescale,divide_eq _ _ _ _ _ _ _ (by decide),times_eq,alpha]
  push_cast
  ring

theorem edgeSum_eq (s : Points) :
    observe s (edgeSum A) =
      bill (s.list.map slack) (fun j => observe s (S4.sym4 (A j))) := by
  rw [observe,edgeSum,total_eq,bill]
  refine sum_congr rfl fun j _ => ?_
  rw [S4.part,S4.multiply_eq,S4.es_eq _ _ _ _ _ _ (by decide)]
  simp only [Nat.cast_one,Nat.cast_ofNat,SixPack.list]
  rfl

theorem residual_ok
    (hp : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false)
    (hm : ∀ {s : Points}, valid s → observe s (residual A R) ≤ fee4)
    (v : valid s) (g : 0 ≤ observe s R) :
    Kernel.four profile.L profile.T s.x s.y s.z s.u s.v s.w +
      alpha * bill (s.list.map slack) (fun j => observe s (S4.sym4 (A j))) ≤ fee4 := by
  have e := hm v
  have add (a b : Frac) : observe s (a+b) = observe s a + observe s b := add_eq _ _ _ _ _ _ _ _
  rw [residual,add,disjoint_eq s hp,rescale_eq,add,edgeSum_eq] at e
  exact le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left g) (show 0 ≤ alpha by unfold alpha; positivity))) e

#print axioms disjoint_eq
#print axioms residual_ok
end
end D4.Pin.Charge.Quartet
