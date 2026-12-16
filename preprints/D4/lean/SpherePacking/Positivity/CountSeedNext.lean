import CountSeedProposal

/-!
The input to a later stage may include many earlier stages. Reuse the
integer literals proposed for those subtrees. The actual kernel proof
checks each new equation and composes it with its predecessors by Run.
-/
namespace D4.Seed.Proposal
open Lean Elab Term

def stageFuel (fuel : Nat) (saved : List (Name × Int)) (r : Array Int)
    (ks : Array Nat) (s t : Nat) (p : Expr) : TermElabM Int := do
  let fuel+1 := fuel | throwError "stage recursion depth exceeded"
  if let .const name _ := p then
    if let some z := saved.lookup name then return z
  if p.isAppOfArity ``Plan.add 2 then
    let a ← stageFuel fuel saved r ks s t p.appFn!.appArg!
    let b ← stageFuel fuel saved r ks s t p.appArg!
    return a+b
  if p.isAppOfArity ``Plan.mul 2 then
    let j ← number p.appFn!.appArg!
    unless j ≤ 6 && t > 0 do throwError "bad factor in stage"
    let z ← stageFuel fuel saved r ks s (t-1) p.appArg!
    return timesFuel 32 ks 6 j (s+t-1) z
  evalFuel 256 r ks s t ((1 <<< r.size)-1) p

elab "seedNext% " w:num s:num t:num p:ident r:ident
    "[" ps:ident,* "]" "[" ys:ident,* "]" : term => do
  let some rows := (listAux (← val r)).bind (·.mapM integer) | throwError "literal rows required"
  unless 0 < rows.length && rows.length ≤ 400 && 0 < w.getNat && w.getNat ≤ 8192 &&
         s.getNat + t.getNat ≤ 16 && ps.getElems.size == ys.getElems.size do
    throwError "bad stage parameters"
  let mut saved : List (Name × Int) := []
  for pi in ps.getElems, yi in ys.getElems do
    let key ← resolveGlobalConstNoOverload pi
    if (saved.lookup key).isSome then throwError "duplicate stage"
    let some z := integer (← val yi) | throwError "integer literal for prior stage required"
    saved := (key,z) :: saved
  let z ← stageFuel 256 saved rows.toArray (widthTable w.getNat) s.getNat t.getNat (← val p)
  return Lit.asInt z

end D4.Seed.Proposal
