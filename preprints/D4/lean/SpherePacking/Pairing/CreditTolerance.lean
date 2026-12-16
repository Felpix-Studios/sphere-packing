import PaymentCreditBound
import CreditTables
import CreditResidual

/-! Uniform cancellation for the same eleven terms used by the credit law. -/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Six Six.Frac Finset
set_option maxHeartbeats 4000000

theorem settled (s : Points) :
    observe s (residual edge extra) =
    Settlement.amount s.x s.y s.z s.u s.v s.w := by
  have add (a b : Frac) : observe s (a+b) = observe s a + observe s b :=
    add_eq _ _ _ _ _ _ _ _
  rw [residual,add,rescale_eq,add]
  simp only [observe,disjoint,extra,edgeSum,add_eq,total_eq,sum_range_succ,range_zero,
    sum_empty,zero_add,Settlement.amount]
  congr 2
  ac_rfl

theorem tolerance {s : Points} (v : valid s) :
    observe s (residual edge extra) ≤ fee4 := by
  rw [settled]
  apply Settlement.bound
  intro x hx
  exact abs_le.mpr ⟨v.left _ hx, (v.right _ hx).trans (by norm_num [upper])⟩

#print axioms settled
#print axioms tolerance
end D4.Pin.Charge.Quartet
