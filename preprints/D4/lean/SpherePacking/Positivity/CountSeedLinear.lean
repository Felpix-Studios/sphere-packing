import CountSeedPlan

namespace D4.Seed

/-!
## Bounded blocks of matrix times column-vector computations

These functions isolate the integer multiplications from the real
semantics of the quadratic form. The block arguments allow each batch
to be checked in a separate declaration.
-/

def atI (v : List Int) (i : Nat) := v[i]?.getD 0

def atG (w : Nat) (g : List Nat) (i j : Nat) :=
  let a := g[i]?.getD 0
  let t := Nat.mod (Nat.shiftRight a (Nat.mul (Nat.succ w) j)) (Nat.shiftLeft 1 (Nat.succ w))
  Int.sub (Int.ofNat t) (Int.ofNat (Nat.shiftLeft 1 w))

def rdot (w : Nat) (g : List Nat) (i : Nat) (v : List Int) : Nat → Int
  | 0 => 0
  | k+1 => Int.add (rdot w g i v k) (Int.mul (atG w g i k) (atI v k))

def rvec (n : Nat) (r : List Int) (i : Nat) :=
  if Nat.blt i n then atI r i else 0

def rangeOK (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => f i && rangeOK f (Nat.succ i) n

def colOK (w d : Nat) (p : Plan) (v : List Int) (i : Nat) :=
  decide (p.column w d i d [0,0,0,0,0,0] = atI v i)

def rowOK (g : List Nat) (n : Nat) (v r : List Int) (i : Nat) :=
  decide (rdot 202 g i v n = atI r i)

end D4.Seed
