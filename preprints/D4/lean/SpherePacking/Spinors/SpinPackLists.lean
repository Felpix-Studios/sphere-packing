import SpinData
import CountCompact

/-! Small radix polynomials in u and v with a sparse index for angular powers. -/
namespace D4.Kernel.Pack
open Spin.Sparse

def code (w i j : Nat) (z : Int) : Int :=
  Int.shiftLeft z (Nat.mul w (Nat.add i (Nat.mul 9 j)))

def norm (w p q r t : Nat) : Int :=
  let x := code w 1 0 1
  let y := code w 0 1 1
  Int.mul (Int.mul ((2*(1+x))^p) ((2*(1-x))^q))
          (Int.mul ((2*(1+y))^r) ((2*(1-y))^t))

structure Heights where
  p : Nat
  q : Nat
  r : Nat
  t : Nat

def ht (l m i j : Nat) (e : Exp) : Heights :=
  ⟨(l-i-(e.a+e.c))/2,(m+i-(e.b+e.d))/2,(l-j-(e.a+e.b))/2,(m+j-(e.c+e.d))/2⟩

def trans (h : Heights) : Heights := ⟨h.r,h.t,h.p,h.q⟩

def address (a b c d : Nat) : Nat :=
  Nat.add (Nat.mul 4096 a) (Nat.add (Nat.mul 256 b) (Nat.add (Nat.mul 16 c) d))

def key (flip : Bool) (e : Exp) : Nat :=
  if flip then address e.a e.c e.b e.d else address e.a e.b e.c e.d

abbrev Grid := List (Nat × Int)

def place (z : Int) (i : Nat) : Grid := [(i,z)]

def merge : Nat → Grid → Grid → Grid
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, a::p, b::q =>
    if Nat.beq a.1 b.1 then (a.1,Int.add a.2 b.2) :: merge n p q
    else if Nat.ble a.1 b.1 then a :: merge n p (b::q)
    else b :: merge n (a::p) q

def plus := merge 65536

def collect {α : Type} (f : α → Grid) : List α → Grid
  | [] => []
  | a::as => plus (f a) (collect f as)

def gather {α : Type} (f : α → Grid) : Nat → List α → Grid
  | 0, xs => collect f xs
  | _+1, [] => []
  | _+1, [a] => f a
  | n+1, a::b::xs =>
    let ys := a::b::xs
    let k := ys.length / 2
    plus (gather f n (ys.take k)) (gather f n (ys.drop k))

def parts {α : Type} (f : α → Grid) (xs : List α) := gather f 12 xs

def lump (w l m i j : Nat) (flip : Bool) (z : Int) (u : Item) : Grid :=
  let e := u.1
  let h := ht l m i j e
  let h := if flip then trans h else h
  place (Int.mul (Int.mul u.2 z) (norm w h.p h.q h.r h.t)) (key flip e)

def pull (w l m i j : Nat) (flip : Bool) (z : Int) : Grid :=
  parts (lump w l m i j flip z) (raw14 l m i j)

def colIndex (r : Packed.Spin) (i : Nat) := r.m%2+2*i

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => Int.add (sumInt f n) (f n)

def order (r : Packed.Spin) := (r.mat.n - r.extra.toNat) / r.count

end D4.Kernel.Pack
