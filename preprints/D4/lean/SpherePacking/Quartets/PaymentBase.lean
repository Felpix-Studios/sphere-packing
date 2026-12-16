import PaymentUnsigned
namespace D4.Seed.Unsigned

/-! For a coefficient bound B, add B to every signed digit. Each digit now
lies in [0,2B]. No borrow is needed when reading a block with two shifts. -/
def fill (w b : Nat) : Nat → Nat → Nat
  | 0, _ => b
  | n+1, d => Nat.rec (motive := fun _ => Nat) b (fun i t =>
    join (bits w (n+1) i) t (fill w b n (i+1))) d

def enc (w b n d : Nat) (z : Int) : Nat :=
  (Int.add z (Int.ofNat (fill w b n d))).toNat

def dec (w b n d : Nat) (a : Nat) : Int :=
  Int.sub (Int.ofNat a) (Int.ofNat (fill w b n d))

def resizeHead (w v n : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z =>
    let i := bits w (n+1) d
    join (bits v (n+1) d) (resizeHead w v n f d (lo i z)) (f (d+1) (hi i z))

def resize (w v : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ z => z
  | n+1 => resizeHead w v n (resize w v n)

def widen (w v b n d : Nat) (z : Int) :=
  dec v b n d (resize w v n d (enc w b n d z))

def swap (w b n j d : Nat) (z : Int) :=
  dec w b (n+2+j) d (adjacent w n j d (enc w b (n+2+j) d z))

end D4.Seed.Unsigned
