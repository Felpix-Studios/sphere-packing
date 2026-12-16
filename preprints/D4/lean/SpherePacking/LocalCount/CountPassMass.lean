import CountPassMass0
import CountPassMass1
import CountPassMass2
import CountPassMass3

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem triple : Radial.offer.Triple (face Data.faceMass) := by
  apply transfer
  intro i k
  cases i <;> cases k
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3

#print axioms triple

end D4.Formula.Corners
