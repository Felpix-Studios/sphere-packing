import PaymentPlanStage

namespace D4.Seed.Plan

def update (w s b : Nat) (z a : Int) (p : Plan) (t : Nat) : Int :=
  Int.add a (product w 6 s b z p t)

end D4.Seed.Plan

namespace D4.Seed.Stage
open Lean Elab Term

elab "passWord% " w:num s:num b:num z:ident a:ident t:num p:str : term => do
  let plan ← termPlan p.getString
  return literal (Plan.update w.getNat s.getNat b.getNat (← fetch z) (← fetch a) plan t.getNat)

elab "fundWord% " w:num b:num s:num k:num id:ident : term => do
  let z := Unsigned.widen 384 w.getNat b.getNat 6 s.getNat (← fetch id)
  return literal (Int.mul (Int.ofNat k.getNat) z)
end D4.Seed.Stage
