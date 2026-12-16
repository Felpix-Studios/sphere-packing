import PaymentNaturalOps

namespace D4.Seed.Unsigned

def moveLast (w d : Nat) (a : Nat) :=
  adjacent w 0 4 d (adjacent w 1 3 d (adjacent w 2 2 d (adjacent w 3 1 d a)))

def pairSum (w d : Nat) (a : Nat) :=
  let x := moveLast w d a
  let y := rel23 w d x
  Nat.add (Nat.add x y) (rel34 w d y)

def partners (w b d : Nat) (z : Int) :=
  dec w (3*b) 6 d (pairSum w d (enc w b 6 d z))

end D4.Seed.Unsigned
