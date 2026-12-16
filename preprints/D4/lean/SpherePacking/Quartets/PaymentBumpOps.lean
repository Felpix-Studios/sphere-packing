import PaymentBase

namespace D4.Seed.Unsigned

def bumpTail (w b n : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, z => join w b (f 0 z)
  | d+1, z =>
    let i := bits w n d
    join (bits w n (d+1)) (bumpTail w b n f d (lo i z)) (f (d+1) (hi i z))

def bump (w b : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, z => z
  | n+1, 0, d, z => join (bits w (n+1) d) z (fill w b n (d+1))
  | n+1, j+1, d, z => bumpTail w b (n+1) (bump w b n j) d z

def timesVar (w b n j d : Nat) (z : Int) :=
  dec w b n (d+1) (bump w b n j d (enc w b n d z))

end D4.Seed.Unsigned
