import CountOnlyQuartet
import CreditPhysical

/-! `Quartets.actual` combines the three count certificates with pairing.
    It bounds the count at every center by 24 and characterizes equality. -/

noncomputable section
namespace D4.Tuple
open Rigidity (scaledD4)
open Physical
open scoped Classical

theorem Quartets.certificates (q : Quartets) : Certificates scaledD4 :=
  fun s _ o _ => (q.inputs (support_realized s o)).reduce (Pin.Charge.physical s o)
    (support_diag s o) (support_lower s o) (support_positive s o)

theorem Quartets.actual (q : Quartets) {s : Finset E} {o : E}
    (hs : Window4.Packing (s : Set E)) (ho : o ∈ s) :
    count s o ≤ 24 ∧ (count s o = 24 ↔
      (support s o).card = 24 ∧ (∀ x ∈ support s o, dist x o = 2) ∧
        regularDirections scaledD4 s o) :=
  actualCount hs ho (q.certificates s hs o ho)

#print axioms Quartets.certificates
#print axioms Quartets.actual
end D4.Tuple
