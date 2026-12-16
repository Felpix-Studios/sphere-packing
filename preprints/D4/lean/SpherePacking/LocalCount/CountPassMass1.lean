import CornerRow1
import SpinBankMass

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

theorem bound1 : Bound false true :=
  bound1_of Kernel.SpinMass.poly_eq

#print axioms bound1

end D4.Formula.Corners
