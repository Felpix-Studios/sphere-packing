import Init

/-!
## Dense coefficient words on a simplex

An integer word represents a polynomial of degree at most d in n variables.
The exponents run in descending lexicographic order, starting in the low bits.
Reserve w bits per signed digit. At positive degree the split is x*P+Q,
where Q omits the first variable. The low block holds P.

`bump w n j d` raises the degree by one and multiplies by variable j. For
j ≥ n the multiplier is one. This is the extra homogeneous coordinate.
-/

namespace D4.Seed

def slots : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, d => Nat.rec (motive := fun _ => Nat) 1 (fun k t => Nat.add t (slots n (k+1))) d

def bits (w n d : Nat) := Nat.mul w (slots n d)

def join (k : Nat) (p q : Int) := Int.add p (Int.shiftLeft q k)

def high (k : Nat) (z : Int) :=
  Int.shiftRight (Int.add (Int.add z z) (Int.ofNat (Nat.shiftLeft 1 k))) (Nat.succ k)

def low (k : Nat) (z : Int) := Int.sub z (Int.shiftLeft (high k z) k)

def bumpTail (w n : Nat) (f : Nat → Int → Int) : Nat → Int → Int
  | 0, z => Int.shiftLeft (f 0 z) w
  | d+1, z =>
    let k := bits w n d
    join (bits w n (d+1)) (bumpTail w n f d (low k z)) (f (d+1) (high k z))

def bump (w : Nat) : Nat → Nat → Nat → Int → Int
  | 0, _, _, z => z
  | _+1, 0, _, z => z
  | n+1, j+1, d, z => bumpTail w (n+1) (bump w n j) d z

end D4.Seed
