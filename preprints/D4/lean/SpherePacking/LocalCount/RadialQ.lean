import CountQBasis
import CountRadialData

/-! Packed exact trivariate expressions. The first coordinate is the
cosine and the other two are the inward site fractions. -/
noncomputable section
namespace D4.Radial.Cube
open Credit.Triple

def blend (p a b : Q) := p*a + (1-p)*b

def bb (n i : ℕ) (x : Q) := Q.scale (n.choose i) (x^(n-i)) * (1-x)^i

def quad (m : Packed.Matrix) (x : Q) :=
  Q.form m.n (Packed.values m.g) (Q.cheb x) (Q.cheb x)

def interval (q : Charge) (x : Q) := quad q.A x + (1-x^2)*quad q.B x

def weight (q : Charge) (y z : Q) :=
  bb 7 q.i y * bb 7 q.j z + (if q.i = q.j then 0 else bb 7 q.j y * bb 7 q.i z)

def muls (x y z : Q) : List Charge → Q
  | [] => 0
  | q::t => interval q x * weight q y z + muls x y z t

def locate (side : Bool) (x : Q) :=
  if side then Q.scale 8 x - 5 else (Q.scale 4 x + 1) / (3:ℕ)

def radius (x : Q) :=
  2 + (Q.const 2828427124746190097603378 1000000000000000000000000 - 2) * (1-x)

def gap (x y z : Q) :=
  (radius y ^ 2 + radius z ^ 2 - 4 + Q.const 16 1000000000000000000000000 -
    Q.scale 2 x * radius y * radius z) / (8:ℕ)

def correction (side : Bool) (w : ℕ) (C : List Charge) :=
  let x := Q.X w
  let y := Q.Y w
  let z := Q.Z w
  gap x y z * muls (locate side x) y z C

def free (x y z : Q) :=
  Q.sum (fun k => Q.zonal x (k+1) *
    Q.form 7 (MassData.block k) (fun i => bb 6 i y) (fun j => bb 6 j z)) 16

def angular (F : Block.Bank) (x : Q) (a b : Bool) :=
  Q.sum (fun k => (1-x^2)^k * Q.form (Block.double k) (F k)
    (Q.leg k 3 4 x a) (Q.leg k 3 4 x b)) 9

def corner (F : Block.Bank) (x z : Q) :=
  let t := angular F x
  blend z (blend z (t false false) (t false true)) (blend z (t true false) (t true true))

def pivot (x w z : Q) :=
  blend w (corner MassData.pivot₀ x z) (corner MassData.pivot₁ x z)

def corners (x y z : Q) :=
  (z^3 * pivot x (y^3) (z^3) + y^3 * pivot x (z^3) (y^3)) / (2:ℕ)

end D4.Radial.Cube
