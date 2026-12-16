import SieveAffineStage

/-! Propose the widened partner directly from the original spin table.
This keeps the arithmetic imports small. The full proof checks this
literal against Unsigned.widen on the verified PaymentK partner. -/
namespace D4.Seed.PairProposal
open Lean Elab Term

private def offset (n d : Nat) : Nat :=
  match n with
  | 1 => d
  | 2 => d*(d+1)/2
  | 3 => d*(d+1)*(d+2)/6
  | 4 => d*(d+1)*(d+2)*(d+3)/24
  | 5 => d*(d+1)*(d+2)*(d+3)*(d+4)/120
  | _ => d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/720

private def index (a b c d e f : Nat) : Nat :=
  let i := 16-a
  let j := i-b
  let k := j-c
  let p := k-d
  let q := p-e
  offset 6 i + offset 5 j + offset 4 k + offset 3 p + offset 2 q + (q-f)

private def combine (w : Nat) (xs : Array Int) : Option Int := do
  let mut acc := xs
  let mut stride := w
  for _ in [:17] do
    let mut next := #[]
    for i in [0:acc.size:2] do
      let some a := acc[i]? | none
      next := next.push (a + ((acc[i+1]?.getD 0) <<< stride))
    acc := next
    stride := 2*stride
  let [v] := acc.toList | none
  return v

private def parse (ln : String) : Option (Nat × Int) := do
  let [x,y] := ln.splitOn "," | none
  let a ← x.toNat?
  let b ← y.toInt?
  guard (toString a == x && toString b == y && b != 0 && b.natAbs < 1 <<< 231 && a < 1 <<< 30)
  return (a,b)

private def make (w : Nat) (tag data : String) : Option Int := do
  guard (256 ≤ w && w ≤ 1024)
  let [hdr,pair,_,_,tail] := data.splitOn "\n#\n" | none
  guard (hdr == "D4-" ++ tag && tail == "end\n")
  let mut prev := 0
  let mut cost := 0
  let mut seen := 0
  let mut values : Array Int := Array.replicate 74613 0
  for ln in pair.splitOn "\n" do
    let (k,z) ← parse ln
    let a := k >>> 25
    let b := (k >>> 20) % 32
    let c := (k >>> 15) % 32
    let d := (k >>> 10) % 32
    let e := (k >>> 5) % 32
    let f := k % 32
    guard (prev ≤ k && a+b+c+d+e+f ≤ 16)
    prev := k+1
    seen := seen+1
    cost := cost + z.natAbs
    for i in [index a c d e f b, index c a d e b f, index c d a b e f] do
      guard (i < values.size)
      values := values.modify i (· + z)
  guard (seen == 36264 && cost ≤ 1 <<< 240)
  combine w values

elab "sievePartner% " w:num key:str : term => do
  let tag := key.getString
  unless ["Mass","I","II","U"].contains tag do throwError "unknown partner"
  let ctx ← readThe Lean.Core.Context
  let root := (System.FilePath.mk ctx.fileName).parent.getD "."
  let name := "Spin" ++ tag ++ ".coeff"
  let file := root / name
  let some n := make w.getNat tag (← IO.FS.readFile file) | throwError "invalid pair input"
  return D4.Seed.Stage.literal n

#guard parse "0,-2" == some (0,-2)
#guard (parse "1,2.5").isNone
#guard (parse "00,3").isNone
#guard (parse "1073741824,1").isNone
#guard (parse "5,0").isNone
end D4.Seed.PairProposal
