import CountDominance

/-! Dense symmetric integer tables for the count and credit Gram checks.
    Row words start with column zero in the least significant field.
    The sign offset is 2^w. Each field therefore needs w+1 bits. -/
namespace D4.Gram

def field (w row j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight row (Nat.mul (Nat.succ w) j)) (Nat.shiftLeft 1 (Nat.succ w))

def entry (w : Nat) (G : List Nat) (i j : Nat) : Int :=
  Int.ofNat (field w (G[i]?.getD 0) j) - Int.ofNat (Nat.shiftLeft 1 w)

end D4.Gram
