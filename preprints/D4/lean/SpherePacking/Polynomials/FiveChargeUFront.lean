import FiveChargeUDeep

namespace D4.Seed.FourthU
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

open Lean Elab Term Spectral
elab "fourthFrontU% " z:ident : term => do
  let raw ← D4.Seed.Spectral.Stage.fetchNat z
  return mkRawNatLit (front 896 5 0 16 raw)

noncomputable def frontValue : Nat := fourthFrontU% deepValue
theorem checkedFront : front 896 5 0 16 deepValue = frontValue := by decide +kernel
#print axioms checkedFront
end D4.Seed.FourthU
