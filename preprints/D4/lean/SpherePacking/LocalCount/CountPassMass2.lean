import CornerRow2
import SpinBankMass

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem bound2 : Bound true false :=
  bound2_of Kernel.SpinMass.poly_eq

#print axioms bound2

end D4.Formula.Corners
