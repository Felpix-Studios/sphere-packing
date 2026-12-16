import PaymentBase

/-!
The two leading coordinates are the current variable and homogeneous
slack. Raising slack only redistributes whole blocks. In Chebyshev
multiplication the forward step uses the current word unchanged. The
backward step lowers the positive exponents and raises slack twice,
except that exponent zero becomes one.
-/
namespace D4.Seed.Spectral

def lag (w n : Nat) : Nat → Int → Int
  | 0, z => Int.shiftLeft z w
  | d+1, z =>
    let k := bits w n d
    join (bits w n (d+1)) (lag w n d (low k z)) (high k z)

def back (w n : Nat) : Nat → Int → Int
  | 0, z => z
  | d+1, z =>
    let k := bits w n d
    Int.add (lag w n (d+1) (lag w n d (low k z))) (join k 0 (high k z))

def line (w n d : Nat) (l r z : Int) : Int :=
  let shift := Int.mul r (Int.add z (back w n d z))
  if l == 0 then shift else Int.add (Int.mul l (lag w n d z)) shift

def horner (w n : Nat) (l r : Int) : Nat → Int → Int
  | 0, z => z
  | d+1, z =>
    let k := bits w n d
    let p := horner w n l r d (low k z)
    Int.add (line w n d l r p) (join k 0 (high k z))

def raiseSlack (w n m : Nat) : Nat → Int → Int
  | 0, z => z
  | d+1, z =>
    let k := bits w n d
    join k (Int.mul (Int.ofNat m) (raiseSlack w n m d (low k z))) (high k z)

open Unsigned

def diff (M a : Nat) : Nat := Nat.add (Nat.sub a M) (Nat.sub M a)

def costHead (w M n : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, a => diff M a
  | d+1, a =>
    let k := bits w (n+1) d
    Nat.add (costHead w M n f d (lo k a)) (f (d+1) (hi k a))

def cost (w M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => diff M a
  | n+1, d, a => costHead w M n (cost w M n) d a

def flipLast (w : Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z =>
    let i := bits w 1 d
    Unsigned.join w (hi i z) (flipLast w d (lo i z))

def deep (w : Nat) : Nat → Nat → Nat → Nat
  | 0 => flipLast w
  | j+1 => Unsigned.over w (j+1) (deep w j)

def front (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, a => a
  | i+1, n, d, a => front w i (n+1) d (Unsigned.adjacent w n i d a)

structure Key where
  l : Int
  r : Int
  deriving DecidableEq, Repr

def Key.fits (a : Key) (m : Nat) : Prop :=
  2*(a.l.natAbs + 3*a.r.natAbs) ≤ 3*m
instance (a : Key) (m : Nat) : Decidable (a.fits m) :=
  inferInstanceAs (Decidable (2*(a.l.natAbs + 3*a.r.natAbs) ≤ 3*m))

def cube : Key := ⟨0,1⟩
def budget (b d m : Nat) := b*(2*m)^d*4^6

def unpin (w M d m : Nat) (z : Int) : Nat :=
  let p := deep w 5 d (enc w M 6 d z)
  let q := front w 5 0 d p
  enc w M 6 d (raiseSlack w 6 m d (dec w M 6 d q))

def pass (w M d i : Nat) (k : Key) (a : Nat) : Nat :=
  let p := front w (i+1) (4-i) d a
  let q := horner w 6 k.l k.r d (dec w M 6 d p)
  Unsigned.exchange w 4 d (enc w M 6 d q)

def last (w M d : Nat) (k : Key) (a : Nat) : Nat :=
  pass w M d 4 k (deep w 5 d a)

def charge (w d b m : Nat) (z : Int) (k₁ k₂ k₃ k₄ k₅ k₆ : Key) : Nat :=
  let M := budget b d m
  let a := unpin w M d m z
  let c₁ := pass w M d 0 k₁ a
  let c₂ := pass w M d 1 k₂ c₁
  let c₃ := pass w M d 2 k₃ c₂
  let c₄ := pass w M d 3 k₄ c₃
  let c₅ := pass w M d 4 k₅ c₄
  cost w M 6 d (last w M d k₆ c₅)

def uniformCharge (w d b : Nat) (z : Int) : Nat :=
  charge w d b 2 z cube cube cube cube cube cube

end D4.Seed.Spectral
