import CountSeedReader

/-!
The evaluator in this elaborator only supplies a proposed integer. It uses
signed arithmetic and precomputed simplex widths. Separate theorems use
kernel reduction of the unsigned algorithm to verify every proposal.
-/
namespace D4.Seed.Proposal
open Lean Elab Term

def widthTable (w : Nat) : Array Nat := Id.run do
  let mut ks := #[]
  for n in [:7] do
    for d in [:17] do
      let t := n*17+d
      let k := if n == 0 || d == 0 then w else ks[t-1]! + ks[t-17]!
      ks := ks.push k
  return ks

def timesFuel (fuel : Nat) (ks : Array Nat) (n j d : Nat) (z : Int) : Int :=
  match fuel with
  | 0 => 0
  | fuel+1 =>
    if n == 0 || j == 0 then z
    else if d == 0 then (timesFuel fuel ks (n-1) (j-1) 0 z) <<< ks[0]!
    else
      let k := ks[n*17+d-1]!
      let h := (z + Int.ofNat (1 <<< (k-1))) >>> k
      let a := timesFuel fuel ks n j (d-1) (z - (h <<< k))
      let b := timesFuel fuel ks (n-1) (j-1) d h
      a + (b <<< ks[n*17+d]!)

def number (e : Expr) : TermElabM Nat := do
  let some n := natural e | throwError "a natural literal is required"
  return n

def evalFuel (fuel : Nat) (r : Array Int) (ks : Array Nat) (s t mask : Nat) (p : Expr) :
    TermElabM Int := do
  let fuel+1 := fuel | throwError "plan recursion depth exceeded"
  if let .const name _ := p then
    let some body := (← getConstInfo name).value? | throwError "plan body unavailable"
    return ← evalFuel fuel r ks s t mask body
  if p.isAppOfArity ``Plan.term 2 then
    let i ← number p.appFn!.appArg!
    let some c := integer p.appArg! | throwError "signed scalar required"
    unless t == 0 && i < r.size do throwError "invalid homogeneous term"
    return if mask.testBit i then c*r[i]! else 0
  if p.isAppOfArity ``Plan.add 2 then
    let a ← evalFuel fuel r ks s t mask p.appFn!.appArg!
    let b ← evalFuel fuel r ks s t mask p.appArg!
    return a+b
  if p.isAppOfArity ``Plan.mul 2 then
    let j ← number p.appFn!.appArg!
    unless j ≤ 6 && t > 0 do throwError "invalid factor"
    let z ← evalFuel fuel r ks s (t-1) mask p.appArg!
    return timesFuel 32 ks 6 j (s+t-1) z
  if p.isAppOfArity ``Plan.keep 2 then
    let m ← number p.appFn!.appArg!
    return ← evalFuel fuel r ks s t (mask &&& m) p.appArg!
  throwError "plan constructor expected"

elab "seedEval% " w:num s:num t:num p:ident r:ident : term => do
  let some rows := (listAux (← val r)).bind (·.mapM integer) | throwError "literal rows required"
  unless 0 < rows.length && rows.length ≤ 400 && 0 < w.getNat && w.getNat ≤ 8192 &&
         s.getNat + t.getNat ≤ 16 do throwError "bad contraction parameters"
  let z ← evalFuel 256 rows.toArray (widthTable w.getNat) s.getNat t.getNat
    ((1 <<< rows.length)-1) (← val p)
  return Lit.asInt z

end D4.Seed.Proposal
