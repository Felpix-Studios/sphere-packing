import PaymentBase

/-! The action on edge variables of the three generators of S4.
The sums use integral numerators and carry no intermediate denominators. -/
namespace D4.Seed.Unsigned

def rel12 (w d : Nat) (z : Nat) : Nat :=
  adjacent w 2 2 d (adjacent w 1 3 d (adjacent w 3 1 d (adjacent w 2 2 d z)))

def rel23 (w d : Nat) (z : Nat) : Nat :=
  adjacent w 4 0 d (adjacent w 0 4 d z)

def rel34 (w d : Nat) (z : Nat) : Nat :=
  adjacent w 3 1 d (adjacent w 1 3 d z)

def two (w d : Nat) (z : Nat) := Nat.add z (rel12 w d z)
def six (w d : Nat) (z : Nat) :=
  let a := two w d z
  let b := rel23 w d a
  Nat.add (Nat.add a b) (rel12 w d b)
def total (w d : Nat) (z : Nat) :=
  let a := six w d z
  let b := rel34 w d a
  let c := rel23 w d b
  Nat.add (Nat.add (Nat.add a b) c) (rel12 w d c)
def sym (w b d : Nat) (z : Int) : Int :=
  dec w (24*b) 6 d (total w d (enc w b 6 d z))
end D4.Seed.Unsigned
