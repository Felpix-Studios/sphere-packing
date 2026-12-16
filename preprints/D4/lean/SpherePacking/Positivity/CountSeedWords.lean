import Lean.Elab.Term

/-! The elaborator emits a closed integer literal. The kernel checks all
    arithmetic with that literal, independently of this input format.
    Every sparse entry records its zero-based position and signed value.
    Input order is strictly descending so a left shift appends the next
    block of low fields. -/
namespace D4.Seed.Lit
open Lean

def assemble (w n : Nat) (src : String) : Option Int := do
  guard (0 < w && w ≤ 8192 && 0 < n && n ≤ 100000)
  let mut pos := n
  let mut output := (0:Int)
  for token in src.splitOn " " do
    let [i,s] := token.splitOn "," | none
    let j ← i.toNat?
    let z ← s.toInt?
    guard (toString j == i && toString z == s && j < pos && z != 0 &&
      z.natAbs * 2 < 1 <<< w)
    output := (output <<< (w*(pos-j))) + z
    pos := j
  return output <<< (w*pos)

def asInt : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

elab "seedWord% " w:num n:num src:str : term => do
  let some z := assemble w.getNat n.getNat src.getString | throwError "invalid signed word"
  return asInt z

end D4.Seed.Lit
