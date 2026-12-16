import CountSeedCode

namespace D4.Seed.Unsigned
def join (k p q : Nat) := Nat.add p (Nat.shiftLeft q k)
def hi (k p : Nat) := Nat.shiftRight p k
def lo (k p : Nat) := Nat.land p (Nat.sub (Nat.shiftLeft 1 k) 1)

def weave (w n : Nat) : Nat → Nat → Nat → Nat
  | 0, a, b => join w (lo w b) (join w a (hi w b))
  | d+1, a, b =>
    let i := bits w (n+1+1) d
    let j := bits w (n+1) (d+1)
    join (bits w (n+1+1) (d+1))
      (weave w n d (lo i a) (lo j b))
      (join j (hi i a) (hi j b))

def exchange (w n : Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z =>
    let i := bits w (n+1+1) d
    weave w n d (exchange w n d (lo i z)) (hi i z)

def over (w n : Nat) (op : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z =>
    let i := bits w (n+1) d
    join i (over w n op d (lo i z)) (op (d+1) (hi i z))

def adjacent (w n : Nat) : Nat → Nat → Nat → Nat
  | 0 => exchange w n
  | j+1 => over w (n+1+1+j) (adjacent w n j)
end D4.Seed.Unsigned
