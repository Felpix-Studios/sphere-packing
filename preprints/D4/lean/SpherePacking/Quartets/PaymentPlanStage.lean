import PaymentStage
import PaymentContractOps

/-! Fully expanded Horner plans from a small prefix notation.
The kernel checks both the plan's projection and its output. -/
namespace D4.Seed.Stage
open Lean Elab Term

def parsePlan : Nat → List String → Option (Plan × List String)
  | 0, _ => none
  | _+1, [] => none
  | k+1, hd::ts => do
    if hd == "+" then
      let (a,ts) ← parsePlan k ts
      let (b,ts) ← parsePlan k ts
      return (.add a b,ts)
    if hd.startsWith "x" then
      let j ← (hd.drop 1).toString.toNat?
      guard (j ≤ 6 && hd == "x" ++ toString j)
      let (a,ts) ← parsePlan k ts
      return (.mul j a,ts)
    let z ← hd.toInt?
    guard (z != 0 && hd == toString z)
    return (.term 0 z,ts)

def planExpr : Plan → Expr
  | .term i c => mkApp2 (mkConst ``Plan.term) (mkRawNatLit i) (literal c)
  | .add a b => mkApp2 (mkConst ``Plan.add) (planExpr a) (planExpr b)
  | .mul j a => mkApp2 (mkConst ``Plan.mul) (mkRawNatLit j) (planExpr a)
  | .keep m a => mkApp2 (mkConst ``Plan.keep) (mkRawNatLit m) (planExpr a)

def termPlan (s : String) : TermElabM Plan := do
  let some (p,[]) := parsePlan 256 (s.splitOn " ") | throwError "invalid polynomial plan"
  return p

elab "formPlan% " p:str : term => do
  return planExpr (← termPlan p.getString)

elab "productWord% " w:num d:num b:num id:ident t:num p:str : term => do
  let z ← fetch id
  let plan ← termPlan p.getString
  return literal (Plan.product w.getNat 6 d.getNat b.getNat z plan t.getNat)
end D4.Seed.Stage
