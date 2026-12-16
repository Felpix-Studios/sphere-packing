import SpinDigits
import SpinRead

/-! Evaluate the integral recurrence in homogeneous coordinates.
No coefficient of the proposed polynomial table is assumed. -/
namespace D4.Spin.Digits
open Sparse

def Rad.cells (p : Rad) := p.u * p.v * p.w * p.t

def slot (p : Rad) (b d r t : Nat) : Nat :=
  b + p.u * (d + p.v * (r + p.w * t))

def rowSlot (p : Rad) (e : Exp) : Nat :=
  slot p e.b e.d ((p.left - (e.a+e.b))/2) ((p.right - (e.c+e.d))/2)

def represent (p : Rad) : Poly → Int
  | [] => 0
  | u::us => sw (p.width * rowSlot p u.1) (u.2 * phase (u.1.b + u.1.d)) + represent p us

/-- Drop the lowest block, rounding the quotient to the closest integer. -/
def liftZ (p : Rad) (x : Int) := (x + sw (p.z-1) 1) >>> p.z

def applyZ (p : Rad) : List Int → Int → Int
  | [], _ => 0
  | c::cs, x =>
    let q := liftZ p x
    c * (x - sw p.z q) + applyZ p cs q

def legal (s m i j : Nat) (e : Exp) :=
  parityOK (m+s) m i j e && Nat.beq ((e.b+e.d)%2) 0

def equal (p : Rad) (D s m i : Nat) (packed : Int) (v : Poly) : Bool :=
  decide ((D : Int) * applyZ p (weights s m i) packed = (denom s m : Int) * represent p v)

end D4.Spin.Digits
