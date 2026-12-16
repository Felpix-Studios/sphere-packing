import CountGramCalc
import Lean.Elab.Term

/-! Read candidate triangular factors and symmetric coefficients from the
original matching certificate. These elaborators produce only literals.
The Gram checker verifies all dot products, signs and residual bounds. -/
namespace D4.Credit.MatrixLit
open Lean Elab Term

private def parseRow (n width : Nat) (s : String) : Option (Array Int) := do
  guard (0 < n && n ≤ 400 && 0 < width && width ≤ 480)
  let count := n * (n+1) / 2
  let mut a := #[]
  for word in s.splitOn " " do
    let some v := word.toNat? | none
    guard (toString v == word && a.size < count)
    let mut u := v
    let r := min 16 (count-a.size)
    for _ in [:r] do
      let z := u % (1 <<< width)
      let b := Int.ofNat (z >>> 1)
      a := a.push (if z % 2 == 1 then -b else b)
      u := u >>> width
    guard (u == 0)
  guard (a.size == count)
  return a

private def loadRow (src : String) (j : Nat) (root : Bool) : Option (Nat × Array Int) := do
  let some row := (src.splitOn "Wire.matrix ")[j+1]? | none
  let head :: g :: _ :: r :: _ := row.splitOn "\"" | none
  let [n,c,w,t] := head.trimAscii.toString.splitOn " " | none
  let n ← n.toNat?
  let c ← c.toNat?
  guard (0 < c)
  let width ← (if root then t else w).toNat?
  return (n, ← parseRow n width (if root then r else g))

private def load (i j : Nat) (root : Bool) : TermElabM (Nat × Array Int) := do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let name := "CreditSet" ++ toString i ++ ".matrix"
  let file := dir / "data" / "gram" / name
  let some a := loadRow (← IO.FS.readFile file) j root | throwError "invalid matrix data"
  return a

private def gram (n w : Nat) (a : Array Int) : Option (List Nat) := do
  let mut rows := #[]
  let bias := ((1:Nat) <<< w)
  for i in [:n] do
    let mut word := 0
    for r in [:n] do
      let j := n-1-r
      let k := max i j
      let some x := a[k*(k+1)/2 + min i j]? | none
      guard (x.natAbs < bias)
      word := (word <<< (w+1)) + (x+Int.ofNat bias).toNat
    rows := rows.push word
  return rows.toList

private def roots (n t q : Nat) (a : Array Int) : Option (List Gram.Root) := do
  let mut rows := #[]
  let bias := ((1:Nat) <<< t)
  for i in [:n] do
    let mut f := 0
    let mut r := 0
    let mut s := 0
    for j in [:n] do
      let x := if j ≤ i then a[i*(i+1)/2+j]?.getD 0 else 0
      guard (x.natAbs < bias)
      let u := (x+Int.ofNat bias).toNat
      f := f + (u <<< (j*q))
      r := (r <<< q) + u
      s := s + u
    rows := rows.push (⟨f,r,s⟩ : Gram.Root)
  return rows.toList

elab "creditMat% " i:num j:num w:num : term => do
  let (n,a) ← load i.getNat j.getNat false
  let some rows := gram n w.getNat a | throwError "invalid Gram width"
  Meta.mkListLit (mkConst ``Nat) (rows.map mkRawNatLit)

elab "creditRoot% " i:num j:num t:num q:num : term => do
  let (n,a) ← load i.getNat j.getNat true
  let some rows := roots n t.getNat q.getNat a | throwError "invalid root width"
  Meta.mkListLit (mkConst ``Gram.Root) (rows.map fun z =>
    mkApp3 (mkConst ``Gram.Root.mk) (mkRawNatLit z.f) (mkRawNatLit z.r) (mkRawNatLit z.s))

#guard (parseRow 2 4 "1106") == some #[1,-2,2]
#guard (parseRow 1 4 "1.5").isNone
#guard (parseRow 1 4 "16").isNone
#guard (parseRow 1 4 "1 2").isNone
#guard (parseRow 2 4 "1106" >>= gram 2 2) == some [21,50]
end D4.Credit.MatrixLit
