import CornerRow0
import SpinBankMass

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem bound0 : Bound false false :=
  bound0_of Kernel.SpinMass.poly_eq

#print axioms bound0

end D4.Formula.Corners
