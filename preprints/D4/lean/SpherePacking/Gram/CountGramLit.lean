import Lean.Elab.Term

/-! Compress source and elaboration by collecting base-10^180 limbs
    directly into a Nat literal. This elaborator emits data only. -/
namespace D4.Gram
open Lean Elab Term

elab "gramNat% " t:str : term => do
  let mut out := 0
  let base := 10^180
  for part in t.getString.splitOn " " do
    let some digit := part.toNat? | throwError "expected an unsigned decimal limb"
    if digit ≥ base then throwError "limb too large"
    out := out * base + digit
  return mkRawNatLit out

end D4.Gram
