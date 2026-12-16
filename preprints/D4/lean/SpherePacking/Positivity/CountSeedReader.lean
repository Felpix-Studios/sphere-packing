import CountSeedWords
import CountSeedLinear

/-!
Generate data for the contraction proof. The kernel checks the integer
equalities separately, including every column and row used.
-/
namespace D4.Seed.Proposal
open Lean Elab Term

def planLit (n : Nat) (src : String) : Option Expr := do
  guard (0 < n && n ≤ 400)
  let mut stack := #[]
  for token in src.splitOn " " do
    if token == "+" then
      let some q := stack.back? | none
      stack := stack.pop
      let some p := stack.back? | none
      stack := stack.pop.push (mkApp2 (mkConst ``Plan.add) p q)
    else if token.startsWith "*" then
      let some p := stack.back? | none
      let j ← (token.drop 1).toString.toNat?
      guard (j ≤ 6)
      stack := stack.pop.push (mkApp2 (mkConst ``Plan.mul) (mkRawNatLit j) p)
    else if token.startsWith "!" then
      let some p := stack.back? | none
      let m ← (token.drop 1).toString.toNat?
      guard (m > 0 && m < 1 <<< n)
      stack := stack.pop.push (mkApp2 (mkConst ``Plan.keep) (mkRawNatLit m) p)
    else
      let [i,s] := token.splitOn "," | none
      let j ← i.toNat?
      let z ← s.toInt?
      guard (j < n && z != 0 && z.natAbs < 1 <<< 64)
      stack := stack.push (mkApp2 (mkConst ``Plan.term) (mkRawNatLit j) (Lit.asInt z))
  guard (stack.size == 1)
  stack.back?

elab "seedPlan% " n:num src:str : term => do
  let some p := planLit n.getNat src.getString | throwError "invalid vector polynomial"
  return p

def val (id : Syntax) : TermElabM Expr := do
  let some e := (← getConstInfo (← resolveGlobalConstNoOverload id)).value?
    | throwError "constant with value required"
  return e

def integer (e : Expr) : Option Int := do
  let .app (.const c _) (.lit (.natVal n)) := e | none
  if c == ``Int.ofNat then return .ofNat n
  if c == ``Int.negSucc then return .negSucc n
  none

def listFuel (fuel : Nat) (e : Expr) : Option (List Expr) := do
  let fuel+1 := fuel | none
  if let .letE _ _ v b _ := e then return ← listFuel fuel (b.instantiate1 v)
  if e.isAppOfArity ``List.nil 1 then return []
  guard (e.isAppOfArity ``List.cons 3)
  return e.appFn!.appArg! :: (← listFuel fuel e.appArg!)

def listAux (e : Expr) := listFuel 1024 e

def natural : Expr → Option Nat
  | .lit (.natVal n) => some n
  | e => e.nat?

elab "seedRows% " n:num g:ident v:ident : term => do
  let n := n.getNat
  let some gram := (listAux (← val g)).bind (·.mapM natural) | throwError "expected Nat literals"
  let some cols := (listAux (← val v)).bind (·.mapM integer) | throwError "expected Int literals"
  unless n > 0 && n ≤ 400 && gram.length == n && cols.length == n do
    throwError "matrix dimension mismatch"
  let mut rows := #[]
  for i in [:n] do
    let mut z := (0:Int)
    let mut j := 0
    let mut t := gram[i]!
    for c in cols do
      z := z + (Int.ofNat (t &&& ((1 <<< 203)-1)) - Int.ofNat (1 <<< 202)) * c
      t := t >>> 203
      j := j+1
    unless t == 0 && j == n do throwError "matrix width mismatch"
    rows := rows.push (Lit.asInt z)
  Lean.Meta.mkListLit (mkConst ``Int) rows.toList

end D4.Seed.Proposal
