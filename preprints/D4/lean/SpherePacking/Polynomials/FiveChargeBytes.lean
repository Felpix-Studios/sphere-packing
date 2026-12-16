import CountSeedBytes

/-! A signed literal with any field width divisible by 64. The proposal
arrives in blocks of up to 4096 limbs of 384 bits. The kernel checks the
arithmetic and the connection with the source words separately. -/
namespace D4.Seed.FourthLit
open Lean

def read (w n sign : Nat) (chunks : Array String) : Option Int := do
  guard (0 < w && w ≤ 2048 && w % 64 == 0 && 0 < n && n ≤ 74613 && sign ≤ 1)
  let mut left := (w*n+383) / 384
  guard (chunks.size == (left+4095)/4096)
  let mut mag := 0
  for chunk in chunks do
    let count := min 4096 left
    let some value := Lit.read64 count 0 chunk | none
    mag := (mag <<< (384*count)) + value.natAbs
    left := left - count
  guard (left == 0 && mag < 1 <<< (w*n) && (sign == 0 || 0 < mag))
  return if sign == 0 then .ofNat mag else -Int.ofNat mag

elab "fourth64% " w:num n:num sign:num "[" src:str,* "]" : term => do
  let some z := read w.getNat n.getNat sign.getNat (src.getElems.map fun x => x.getString)
    | throwError "invalid fourth payment word"
  return Lit.asInt z

end D4.Seed.FourthLit
