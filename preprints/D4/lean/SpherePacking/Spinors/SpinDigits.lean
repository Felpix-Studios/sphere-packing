import Init
namespace D4.Spin.Digits

structure Rad where
  left : Nat
  right : Nat
  width : Nat

def Rad.u (p : Rad) := p.left+1
def Rad.v (p : Rad) := p.right+1
def Rad.w (p : Rad) := p.left/2+1
def Rad.t (p : Rad) := p.right/2+1

def Rad.b (p : Rad) := p.width
def Rad.d (p : Rad) := p.b * p.u
def Rad.r (p : Rad) := p.d * p.v
def Rad.h (p : Rad) := p.r * p.w
def Rad.z (p : Rad) := p.h * p.t

abbrev Pair := Int × Int
def zero : Pair := (0,0)
def base : Pair := (1,0)

def sw (i : Nat) (x : Int) : Int := x <<< i
def cross (p : Rad) (x : Int) : Int := sw p.d x - sw p.b x
def square (p : Rad) (x : Int) : Int :=
  cross p (cross p x) + sw p.h (x - sw (2*p.b) x) +
    sw p.r (x - sw (2*p.d) x) - sw (p.r + p.h) x

def mid (p : Rad) (k : Nat) (x : Int) : Int :=
  (x - sw k x) + sw p.z (x + sw k x)

def aux (p : Rad) (k : Nat) (x : Int) : Int :=
  sw p.z (x + sw k x) - (x - sw k x)

def diag (p : Rad) (k r : Nat) (x : Int) : Int :=
  aux p k (aux p k x) + 4 * sw (p.z+r) x

def first (p : Rad) (a b c : Nat) (A0 A1 B D : Int) (second : Bool) : Int :=
  2 * a * (cross p A0 - (if second then A1 else square p A1)) +
    b * mid p p.b B + c * mid p p.d D

def second (p : Rad) (a b c : Nat) (AA BB DD AB AD BD : Int) : Int :=
  (-4 : Int) * a * (a-1:Int) * sw (p.r+p.h) AA +
  b * (b-1:Int) * diag p p.b p.r BB +
  c * (c-1:Int) * diag p p.d p.h DD +
  4 * a * b * sw p.r (aux p p.d AB) -
  4 * a * c * sw p.h (aux p p.b AD) +
  2 * b * c * aux p p.b (aux p p.d BD)

def step (p : Rad) (a b c : Nat) (A B D AA BB DD AB AD BD : Pair) : Pair :=
  let n : Int := a+b+c
  ((2*n-1) * first p a b c A.1 A.2 B.1 D.1 false -
     (n-1)^2 * second p a b c AA.1 BB.1 DD.1 AB.1 AD.1 BD.1,
   (2*n-1) * first p a b c A.2 A.1 B.2 D.2 true -
     (n-1)^2 * second p a b c AA.2 BB.2 DD.2 AB.2 AD.2 BD.2)

end D4.Spin.Digits
