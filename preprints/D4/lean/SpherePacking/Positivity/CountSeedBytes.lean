import CountSeedWords

/-! Compact closed data for the independent raw Gram sums. The magnitude
uses 64 base64 characters per 384-bit position. Its sign is a separate bit.
No proof depends on the behavior of this text parser. -/
namespace D4.Seed.Lit
open Lean

def code (x : Nat) : Nat :=
  if 65 ≤ x && x ≤ 90 then x-65
  else if 97 ≤ x && x ≤ 122 then x-71
  else if 48 ≤ x && x ≤ 57 then x+4
  else if x == 43 then 62
  else if x == 47 then 63
  else 64

def read64 (n sign : Nat) (src : String) : Option Int := do
  let bytes := src.toUTF8
  guard (0 < n && n ≤ 74613 && sign ≤ 1 && bytes.size == n*64)
  let table := (Array.range 256).map code
  let mut chunks := #[]
  for i in [:n] do
    let mut v := 0
    for j in [:64] do
      let digit := table[bytes[(n-1-i)*64+j]!.toNat]!
      guard (digit < 64)
      v := (v <<< 6) + digit
    chunks := chunks.push v
  let mut width := 384
  for _ in [:17] do
    if chunks.size ≤ 1 then break
    let mut out := #[]
    for i in [0:chunks.size:2] do
      out := out.push (chunks[i]! + (chunks[i+1]?.getD 0 <<< width))
    chunks := out
    width := width*2
  guard (chunks.size == 1 && (sign == 0 || 0 < chunks[0]!))
  return if sign == 0 then .ofNat chunks[0]! else -(Int.ofNat chunks[0]!)

elab "seed64% " n:num sign:num src:str : term => do
  let some z := read64 n.getNat sign.getNat src.getString | throwError "invalid 384-bit word"
  return asInt z

end D4.Seed.Lit
