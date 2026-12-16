import CountQ

/-! Exact pivot, price and free harmonic terms. The form is evaluated
    one row at a time. Each zero leg is left explicit for both labels. -/
namespace D4.Credit.Triple.Q

def unit (c d : Nat) (x : Q) : Q := scale (2*d) (x+1) / (c+d) - 1

def recur (x y : Q) : Nat → Q × Q
  | 0 => (1,y)
  | n+1 =>
    let r := recur x y n
    (r.2,(scale 2 x)*r.2-r.1)

def cheb (x : Q) (n : Nat) := (recur x x n).1
def zonal (x : Q) (n : Nat) := (recur x (scale 2 x) n).1 / (n+1)

def step (x q : Q) : Nat → Q × Q
  | 0 => (1,x)
  | n+1 =>
    let r := step x q n
    (r.2, (scale (2*n+3) (x*r.2) - scale (n+1) (q*r.1)) / (n+2))

def solid (x q : Q) (n : Nat) := (step x q n).1
def reduced (n : Nat) (x y t : Q) :=
  solid (t-x*y) ((1-x*x)*(1-y*y)) n

def leg (k c d : Nat) (x : Q) (b : Bool) (i : Nat) : Q :=
  if i < 9-k then
    if b then 0 else solid (unit c d x) 1 i
  else
    if b then solid (unit c d x) 1 (i-(9-k)) else 0

def entry (g : Array Int) (i j : Nat) :=
  let h := max i j
  const (g[h*(h+1)/2+min i j]?.getD 0) (2^192)

def form (n : Nat) (g : Array Int) (u v : Nat → Q) :=
  sum (fun i => u i * sum (fun j => v j * entry g i j) n) n

def transverse (size : Nat → Nat) (F : Nat → Array Int) (cx dx cy dy : Nat)
    (s t : Bool) (x y z : Q) :=
  sum (fun k => reduced k x y z * form (size k) (F k)
    (leg k cx dx x s) (leg k cy dy y t)) 9

def global (F : Nat → Array Int) (a b : Bool) (x : Q) :=
  sum (fun k => zonal x (k+1) * entry (F k) a.toNat b.toNat) 16

end D4.Credit.Triple.Q
