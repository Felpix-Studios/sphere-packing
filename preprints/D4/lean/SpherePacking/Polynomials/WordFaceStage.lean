import SieveSpinCalc
import PaymentStage
import Lean.Util.Recognizers

/-! Suggest a literal integer for the image of a face. The proof checks
the integer and the exact list of terms independently. -/
namespace D4.Quartet.Face
open Lean Elab Term Kernel.SpinLiteral

def verify (ts : List Nat) (word : Int) :=
  let b := Dense.tree 4 ts
  b.2.isEmpty && Nat.ble b.1.mass (Nat.shiftLeft 1 224) && decide (b.1.value = word)

elab "faceBase% " id:ident : term => do
  let key ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo key).value? | throwError "name a list of face cells"
  let some (_,xs) := e.listLit? | throwError "face cells must be a literal list"
  let ts ← xs.mapM fun x => do
    let .lit (.natVal n) := x | throwError "expected a natural numeral"
    return n
  let (r,tail) := Dense.tree 4 ts
  unless tail.isEmpty && r.mass ≤ 2^224 do throwError "face capacity"
  return Seed.Stage.literal r.value

end D4.Quartet.Face
