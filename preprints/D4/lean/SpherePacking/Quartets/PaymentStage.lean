import PaymentNaturalOps
import Lean.Elab.Term

/-!
# Preparing intermediate integer literals

These term elaborators provide data only. A separate equality proof checks
each proposed integer by reduction in the kernel. The elaborator cannot
add an axiom or discharge a mathematical obligation.
-/
namespace D4.Seed.Stage
open Lean Elab Term Unsigned

def readWord (nm : Name) : TermElabM Int := do
  let some e := (← getConstInfo nm).value? | throwError "definition expected"
  let .app (.const c _) (.lit (.natVal n)) := e | throwError "word literal expected: {nm}"
  if c == ``Int.ofNat then return .ofNat n
  if c == ``Int.negSucc then return .negSucc n
  throwError "integer literal expected: {nm}"

def literal : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def fetch (id : Syntax) : TermElabM Int := do
  readWord (← resolveGlobalConstNoOverload id)

elab "sumWords% " "[" ids:ident,* "]" : term => do
  let mut z := (0:Int)
  for id in ids.getElems do z := z + (← fetch id)
  return literal z

elab "symWord% " w:num b:num d:num id:ident : term => do
  let z ← fetch id
  return literal (sym w.getNat b.getNat d.getNat z)

elab "widenWord% " w:num v:num b:num d:num id:ident : term => do
  let z ← fetch id
  return literal (widen w.getNat v.getNat b.getNat 6 d.getNat z)
end D4.Seed.Stage
