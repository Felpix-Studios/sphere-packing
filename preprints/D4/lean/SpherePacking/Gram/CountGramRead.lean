import Lean.Elab.Term
import CountGramCalc

/-! Read a packed lower triangle as data. The elaborators emit literal lists
of natural numbers or triples of natural numbers. PSD and contraction
proofs check the very same list by kernel reduction. -/
namespace D4.Gram.Input
open Lean Elab Term

def decimal (s : String) : Option Nat := do
  guard (s == "0" || !s.startsWith "0")
  s.toNat?

def decode (n width : Nat) (s : String) : Option (Array Int) := do
  guard (0 < n && n ≤ 400 && 0 < width && width ≤ 400)
  let count := n*(n+1)/2
  let mut terms := #[]
  for tok in s.splitOn " " do
    let mut w ← decimal tok
    guard (terms.size < count)
    let take := min 16 (count-terms.size)
    for _ in [:take] do
      let a := w &&& ((1 <<< width)-1)
      guard (a != 1)
      let c := Int.ofNat (a >>> 1)
      terms := terms.push (if a%2 == 1 then -c else c)
      w := w >>> width
    guard (w == 0)
  guard (terms.size == count)
  return terms

def readLine (line : String) (n scale : Nat) (roots : Bool) : Option (Array Int) := do
  let [head,values,_,z,_] := line.splitOn "\"" | none
  let [a,b,c,d,_] := head.splitOn " " | none
  guard ((← decimal a) == n && 0 < scale && (← decimal b) == scale)
  if roots then decode n (← decimal d) z else decode n (← decimal c) values

private def matrix (label : String) (i n scale : Nat) (roots : Bool) :
    TermElabM (Array Int) := do
  unless !label.isEmpty && label.toList.all Char.isAlphanum && i < 5 do
    throwError "invalid quartet matrix label"
  let ctx ← readThe Lean.Core.Context
  let root := (System.FilePath.mk ctx.fileName).parent.getD "."
  let name := "CountQuartet" ++ label ++ ".matrix"
  let file := root / "data" / "gram" / name
  let entries := ((← IO.FS.readFile file).splitOn "Wire.matrix ").drop 1
  unless entries.length == 5 do throwError "unexpected matrix count"
  let some line := entries[i]? | throwError "matrix index"
  let some coeffs := readLine line n scale roots | throwError "malformed matrix"
  return coeffs

def index (i j : Nat) := i*(i+1)/2+j

elab "gramMatrix% " key:str pos:num size:num scale:num : term => do
  let n := size.getNat
  let A ← matrix key.getString pos.getNat n scale.getNat false
  let mut out := #[]
  let bias : Nat := 1 <<< 202
  for i in [:n] do
    let mut row := 0
    for r in [:n] do
      let j := n-1-r
      let a := A[index (max i j) (min i j)]!
      unless a.natAbs < bias do throwError "coefficient exceeds field width"
      row := (row <<< 203)+(a + Int.ofNat bias).toNat
    out := out.push (mkRawNatLit row)
  Lean.Meta.mkListLit (mkConst ``Nat) out.toList

elab "gramRoot% " key:str pos:num size:num scale:num exponent:num width:num : term => do
  let n := size.getNat
  let t := exponent.getNat
  let q := width.getNat
  unless 0 < t && t < q && q ≤ 512 do throwError "invalid root field width"
  let A ← matrix key.getString pos.getNat n scale.getNat true
  let mut out := #[]
  let bias := 1 <<< t
  for i in [:n] do
    let mut f := 0
    let mut b := 0
    let mut s := 0
    for j in [:n] do
      let z := if j ≤ i then A[index i j]! else 0
      unless z.natAbs < bias do throwError "root exceeds field width"
      let a := (z + Int.ofNat bias).toNat
      f := f + (a <<< (j*q))
      b := (b <<< q)+a
      s := s + a
    out := out.push (mkApp3 (mkConst ``Root.mk) (mkRawNatLit f) (mkRawNatLit b) (mkRawNatLit s))
  Lean.Meta.mkListLit (mkConst ``Root) out.toList

end D4.Gram.Input
