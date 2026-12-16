import DensityAssembly
import CreditComplete

/-! # The pairing input for the global density assembly -/
namespace D4.Global

theorem pairing_checked : Pairing :=
  fun s _ o _ _ => Pin.Charge.physical s o

#print axioms pairing_checked
end D4.Global
