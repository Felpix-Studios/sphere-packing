import CountSeedLinear

namespace D4.Seed

def scalar (a : Nat) :=
   Int.sub (Int.ofNat (Nat.land a (Nat.sub (Nat.shiftLeft 1 203) 1)))
     (Int.ofNat (Nat.shiftLeft 1 202))

def walk : Nat → Nat → List Int → Int
  | 0, _, _ => 0
  | k+1, a, v =>
     Int.add (Int.mul (scalar a) (v.headD 0)) (walk k (Nat.shiftRight a 203) v.tail)

def walkOK (g : List Nat) (n : Nat) (v r : List Int) (i : Nat) :=
  decide (walk n (g[i]?.getD 0) v = atI r i)

end D4.Seed
