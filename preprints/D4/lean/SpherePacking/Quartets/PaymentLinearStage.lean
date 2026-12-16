import PaymentStage
import PaymentShortOps

/-! Signed linear combinations with externally supplied scales.
The following elaborators construct literals. The kernel checks each equation. -/
namespace D4.Seed.Unsigned

def up (w b d : Nat) (z : Int) : Int :=
  dec w b 6 (d+1) (raise w b 6 6 d (enc w b 6 d z))

end D4.Seed.Unsigned
namespace D4.Seed.Stage
open Lean Elab Term Unsigned

elab "extendWord% " w:num b:num d:num id:ident : term => do
  return literal (up w.getNat b.getNat d.getNat (← fetch id))

elab "linearWord% " txt:str "[" ids:ident,* "]" : term => do
  let cs := txt.getString.splitOn " "
  if cs.length != ids.getElems.size then throwError "invalid scale count"
  let mut z := (0:Int)
  for c in cs, id in ids.getElems do
    let some a := c.toInt? | throwError "integer scale required"
    if a == 0 || c != toString a then throwError "invalid scale"
    z := z + a * (← fetch id)
  return literal z

end D4.Seed.Stage
