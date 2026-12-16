import CornerRow3
import SpinBankMass

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem bound3 : Bound true true :=
  bound3_of Kernel.SpinMass.poly_eq

#print axioms bound3

end D4.Formula.Corners
