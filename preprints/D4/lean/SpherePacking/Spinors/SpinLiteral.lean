import SpinSix

/-!
# Integer literals for the spinor polynomials

This elaborator only constructs a list of integer monomials. Nothing in
the proof assumes that parsing was correct. Each resulting polynomial
still needs a proof against the preceding spinor data.
-/

namespace D4.Kernel.SpinLiteral
open Lean D4.Six

def entry (w n : Nat) : Six.Item :=
  let key := Nat.mod n 1073741824
  let bits := Nat.mod (Nat.shiftRight n 30) (Nat.shiftLeft 1 w)
  (⟨key / 33554432,key / 1048576 % 32,key / 32768 % 32,
    key / 1024 % 32,key / 32 % 32,key % 32⟩,
   Int.ofNat bits - Int.ofNat (Nat.shiftLeft 1 (w-1)))

def segment (w : Nat) : Nat → Nat → Six.Poly
  | 0, _ => []
  | k+1, n =>
    if Nat.beq n 0 then [] else entry w n :: segment w k (Nat.shiftRight n (Nat.add w 30))

def decode (w : Nat) (bank : List Nat) : Six.Poly :=
  bank.flatMap (segment w 32)

private def decodeLine (line : String) : Option (Nat × Int) := do
  let [k,v] := line.splitOn "," | none
  let n ← k.toNat?
  let z ← v.toInt?
  if z == 0 || toString n != k || toString z != v then none else
  let e : Six.Exp := ⟨n/33554432,(n/1048576)%32,(n/32768)%32,(n/1024)%32,(n/32)%32,n%32⟩
  if e.u+e.v+e.a+e.b+e.c+e.d > 16 || e.key != n then none else
  return (n,z)

private def readBank (key body : String) (idx w : Nat) : Option (List Nat) := do
  let [head, pair, mix, self, tail] := body.splitOn "\n#\n" | none
  guard (head == "D4-" ++ key && tail == "end\n")
  let data ← [pair,mix,self][idx]?
  let extra := key == "II" || key == "Match"
  let count ← [36264,if extra then 26532 else 0,if extra then 19860 else 0][idx]?
  if data.isEmpty then
    guard (count == 0)
    return []
  let mut rows := #[]
  let mut next := 0
  let mut acc := 0
  let mut i := 0
  let bias := 1 <<< (w-1)
  for line in data.splitOn "\n" do
    let (n,z) ← decodeLine line
    guard (next ≤ n && z.natAbs < bias)
    next := n+1
    let bits := (z+bias).toNat
    acc := acc + (((bits <<< 30) + n) <<< (i%32*(w+30)))
    i := i+1
    if i%32 == 0 then
      rows := rows.push acc
      acc := 0
  guard (i == count)
  if acc != 0 then rows := rows.push acc
  return rows.toList

elab "spin_literal% " k:str i:num : term => do
  let key := k.getString
  unless ["Mass","I","II","U","Match"].contains key do throwError "unknown spinor bank"
  let ctx ← readThe Lean.Core.Context
  let root := (System.FilePath.mk ctx.fileName).parent.getD "."
  let name := "Spin" ++ key ++ ".coeff"
  let file := root / name
  let some w := [232,416,608][i.getNat]? | throwError "invalid polynomial index"
  let some xs := readBank key (← IO.FS.readFile file) i.getNat w | throwError "malformed spinor bank"
  Lean.Meta.mkListLit (mkConst ``Nat) (xs.map mkRawNatLit)

end D4.Kernel.SpinLiteral
