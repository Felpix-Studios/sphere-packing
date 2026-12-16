import FourCreditFlat3
import CreditTables
import CreditFlat4
import CreditFlat5
import CreditFlat6
import CreditFlat7
import CreditFlat8
import CreditOrbits

/-! The six zero-based rows paired with e₁ through e₆. -/
namespace D4.Pin.Charge.Quartet
open Six Six.Frac Finset

theorem edge_pos (s : Points) (j : ℕ) (hj : j ∈ range 6) : 0 ≤ values edge s j := by
  unfold values
  refine S4.sym4_pos ?_ _ _ _ _ _ _
  simp only [mem_range] at hj
  interval_cases j
  · exact G3.pos
  · exact G4.pos
  · exact G5.pos
  · exact G6.pos
  · exact G7.pos
  · exact G8.pos

#print axioms edge_pos
end D4.Pin.Charge.Quartet
