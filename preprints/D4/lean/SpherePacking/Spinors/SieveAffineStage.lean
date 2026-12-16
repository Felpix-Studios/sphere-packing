import SieveAffineOps
import PaymentStage

/-! Propose affine steps as literals. Every literal is independently
checked by kernel reduction before Translate.chain can use it. -/
namespace D4.Seed.Stage
open Lean Elab Term

private def signed (s : String) : TermElabM Int := do
  let some z := s.toInt? | throwError "signed integer required"
  if toString z != s then throwError "canonical signed integer required"
  return z

private def readNat (id : Syntax) : TermElabM Nat := do
  let key ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo key).value? | throwError "literal definition required"
  let .lit (.natVal n) := e | throwError "natural literal required"
  return n

elab "affineStart% " w:num b:num d:num m:num id:ident : term => do
  return mkRawNatLit (Translate.init w.getNat b.getNat d.getNat m.getNat (← fetch id))

elab "affineTurn% " w:num b:num d:num l:str r:str m:num id:ident : term => do
  return mkRawNatLit (Translate.turn w.getNat b.getNat d.getNat
    (← signed l.getString) (← signed r.getString) m.getNat (← readNat id))

elab "affineEnd% " w:num b:num d:num m:num id:ident : term => do
  return literal (Translate.finish w.getNat b.getNat d.getNat m.getNat (← readNat id))

elab "affineWord% " w:num b:num d:num l:str r:str m:num id:ident : term => do
  return literal (affine w.getNat b.getNat d.getNat
    (← signed l.getString) (← signed r.getString) m.getNat (← fetch id))
end D4.Seed.Stage
