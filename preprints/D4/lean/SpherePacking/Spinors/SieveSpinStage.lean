import SieveSpinCalc
import Lean.Elab.Term
import Lean.Util.Recognizers

/-! Build a suggested integer from the actual literal input. The suggested
rank uses a binomial formula. The kernel independently checks its output
using Seed.slots and verifies the degree, size bound and every sign. -/
namespace D4.Kernel.SpinLiteral.Suggest
open Lean Elab Term

private def skip (n t : Nat) : Nat :=
  match n with
  | 1 => t
  | 2 => t*(t+1)/2
  | 3 => t*(t+1)*(t+2)/6
  | 4 => t*(t+1)*(t+2)*(t+3)/24
  | 5 => t*(t+1)*(t+2)*(t+3)*(t+4)/120
  | _ => t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)/720

private def address (key : Nat) : Option Nat := do
  guard (key < 1073741824)
  let mut d := 16
  let mut j := 0
  for i in [:6] do
    let k := (key >>> (5*(5-i))) % 32
    guard (k ≤ d)
    d := d-k
    j := j + skip (6-i) d
  return j

private def make (cells : List Nat) (start count : Nat) : Option Dense.Piece := do
  guard (cells.length == 1134 && 0 < count && start+count ≤ 1134)
  let mut parts := #[]
  let mut last := 74613
  let mut seen := 0
  let mut mass := 0
  for t in (cells.drop start).take count do
    let mut n := t
    let mut v : Int := 0
    for _ in [:32] do
      if n == 0 then break
      let some j := address (n%1073741824) | none
      let c := Int.ofNat ((n >>> 30) % (1 <<< 232)) - Int.ofNat (1 <<< 231)
      guard (j < last && c != 0 && c.natAbs < 1 <<< 231)
      v := (v <<< ((last-j)*256)) + c
      mass := mass + c.natAbs
      last := j
      n := n >>> 262
      seen := seen+1
    guard (n == 0)
    parts := parts.push (last,v)
  guard (seen == min (36264-start*32) (count*32) && mass ≤ 1 <<< 240)
  for _ in [:11] do
    let mut next : Array (Nat × Int) := #[]
    for i in [0:parts.size:2] do
      let some a := parts[i]? | none
      if let some b := parts[i+1]? then
        next := next.push (b.1,(a.2 <<< ((a.1-b.1)*256)) + b.2)
      else
        next := next.push a
    parts := next
  let [(off,n)] := parts.toList | none
  return ⟨off*256,n,mass⟩

private def read (id : Syntax) (start count : Nat) : TermElabM Dense.Piece := do
  let key ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo key).value? | throwError "literal definition required"
  let some (_,xs) := e.listLit? | throwError "expected a list literal"
  let ys ← xs.mapM fun x => do
    let .lit (.natVal n) := x | throwError "expected a natural numeral"
    return n
  let some value := make ys start count | throwError "invalid pair data"
  return value
private def literal : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

elab "sieveSpinWord% " id:ident count:num : term => do
  return literal (← read id 0 count.getNat).value

elab "sieveSpinPiece% " id:ident start:num count:num : term => do
  let part ← read id start.getNat count.getNat
  return mkApp3 (mkConst ``Dense.Piece.mk) (mkRawNatLit part.off)
    (literal part.signed) (mkRawNatLit part.mass)

end D4.Kernel.SpinLiteral.Suggest
