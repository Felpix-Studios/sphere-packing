import CountOrbitCache

/-!
## Integer quartet representatives

This elaborator supplies coefficients, never a proof. The semantic checks
use the resulting list of exact monomials and the same denominator as the
Gram payment. The key uses six base 32 digits in the order of Six.Exp.
-/

namespace D4.Quartet.Literal
open Lean

private def signed : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def readPoly (count : Nat) (src : String) : Option (List Expr) := do
  let mut output := #[]
  let mut prev := 0
  for token in src.splitOn " " do
    let [a,b] := token.splitOn "," | none
    let k ← a.toNat?
    let z ← b.toInt?
    guard (prev ≤ k && toString k == a && toString z == b && z != 0)
    let e : Six.Exp := ⟨k/33554432,k/1048576%32,k/32768%32,k/1024%32,k/32%32,k%32⟩
    guard (e.u + e.v + e.a + e.b + e.c + e.d ≤ 16 && z.natAbs < 2^384)
    let expr := mkApp6 (mkConst ``Six.Exp.mk) (mkRawNatLit e.u) (mkRawNatLit e.v)
      (mkRawNatLit e.a) (mkRawNatLit e.b) (mkRawNatLit e.c) (mkRawNatLit e.d)
    let term := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Six.Exp) (mkConst ``Int)
      expr (signed z)
    output := output.push term
    prev := k+1
  guard (0 < count && count ≤ 5000 && output.size == count)
  return output.toList

elab "quartet_literal% " n:num src:str : term => do
  let some xs := readPoly n.getNat src.getString | throwError "malformed quartet polynomial"
  let mut chunks := #[]
  for row in xs.toChunks 128 do
    chunks := chunks.push (← Lean.Meta.mkListLit (mkConst ``D4.Six.Item) row)
  let parts ← Lean.Meta.mkListLit (mkConst ``D4.Six.Poly) chunks.toList
  return mkApp2 (mkConst ``List.flatten [0]) (mkConst ``D4.Six.Item) parts

end D4.Quartet.Literal
