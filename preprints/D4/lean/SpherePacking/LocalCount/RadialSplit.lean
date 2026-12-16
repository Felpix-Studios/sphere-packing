import BernPack

/-! Closed radial boxes. Only the angular coordinate is split. Every
point of the cube is retained, regardless of its angular determinant. -/
namespace D4.Radial.Cube
open BernBlock

def pass (w : Nat) : Nat → Nat → Bool
  | 0, q => good w q
  | n+1, q => good w q ||
    (pass w n (half w 1 q false) && pass w n (half w 1 q true))

def checked (b q : Nat) := pass 62 6 (narrow b 62 q)
end D4.Radial.Cube
