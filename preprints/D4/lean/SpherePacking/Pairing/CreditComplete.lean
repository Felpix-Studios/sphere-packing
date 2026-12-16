import CreditBridge
import CreditTolerance
import CreditInputs
import CreditExtras
import CreditDispatch
import SpinBankMatch

/-! # Physical low-excess pairing from the checked matching data -/
noncomputable section
namespace D4.Pin.Charge
open D4.Pin.Charge.Quartet D4.Rigidity

theorem signed_third : Third profile face :=
  signed_third_of Kernel.SpinMatch.poly_eq Kernel.SpinMatch.mixPoly_eq Kernel.SpinMatch.selfPoly_eq

theorem signed_fourth : D4.Tuple.Fourth profile.L profile.T upper face fee4 :=
  fourth_of Quartet.extra Kernel.SpinMatch.poly_eq Quartet.edge_pos Quartet.extra_pos
    Quartet.tolerance Quartet.Trade.prices

theorem checked : Checks := ⟨signed_third,signed_fourth⟩

open scoped Classical in
theorem physical (s : Finset E) (o : E) :
    Short.SmallPairing (Physical.support s o) (Physical.cosine o)
      (Physical.regularDirections scaledD4 s o) :=
  checked.physical s o

#print axioms signed_third
#print axioms signed_fourth
#print axioms checked
#print axioms physical
end D4.Pin.Charge
