import CreditChebOps
import PaymentStage

/-! Propose a literal after one stage of the six-variable transform.
Callers must prove the corresponding equality by kernel reduction. -/
namespace D4.Seed.Spectral.Stage
open Lean Elab Term

def fetchNat (id : Syntax) : TermElabM Nat := do
  let nm ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo nm).value? | throwError "definition expected"
  let .lit (.natVal n) := e | throwError "natural literal expected: {nm}"
  pure n

def readKey (s : String) : Option Key := do
  let [a,b] := s.splitOn "," | none
  let l ← a.toInt?
  let r ← b.toInt?
  guard (toString l == a && toString r == b)
  return ⟨l,r⟩

elab "chebUnpin% " w:num M:num d:num m:num z:ident : term => do
  let raw ← D4.Seed.Stage.fetch z
  return mkRawNatLit (unpin w.getNat M.getNat d.getNat m.getNat raw)

elab "chebPass% " w:num M:num d:num i:num key:str x:ident : term => do
  let some k := readKey key.getString | throwError "invalid affine axis"
  let raw ← fetchNat x
  let j := i.getNat
  if j > 5 then throwError "invalid axis index"
  if j == 5 then return mkRawNatLit (last w.getNat M.getNat d.getNat k raw)
  return mkRawNatLit (pass w.getNat M.getNat d.getNat j k raw)

elab "chebCost% " w:num M:num d:num x:ident : term => do
  let raw ← fetchNat x
  return mkRawNatLit (cost w.getNat M.getNat 6 d.getNat raw)

#guard (readKey "-2,1") == some ⟨-2,1⟩
#guard (readKey "1.5,2").isNone
#guard (readKey "0,1,2").isNone
#guard (readKey "00,1").isNone
end D4.Seed.Spectral.Stage
