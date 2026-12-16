import SpinPackLists

/-!
# Two-variable changes of basis for angular exponents

In one elementary change the two input powers are replaced by
(X+Y)ᵃ (X-Y)ᵇ. The output coefficients in increasing degree of X are
computed by repeated multiplication by a linear form.
-/
namespace D4.Kernel.Pack

def step (s : Int) : Int → List Int → List Int
  | c, [] => [c]
  | c, z :: zs => Int.add c (Int.mul s z) :: step s z zs

def line (s : Int) : Nat → List Int → List Int
  | 0, zs => zs
  | n+1, zs => step s 0 (line s n zs)

def rows (a b : Nat) := line 1 a (line (-1) b [1])

def expandRow (key : Nat → Nat → Nat) (z : Int) : Nat → Nat → List Int → Grid
  | _, _, [] => []
  | i, n, c::cs => (key i n,Int.mul c z)::expandRow key z (i+1) (n-1) cs

def changeAt (right : Bool) (t : Nat × Int) : Grid :=
  let a := t.1/4096
  let b := t.1/256%16
  let c := t.1/16%16
  let d := t.1%16
  if right then expandRow (address a b) t.2 0 (c+d) (rows c d)
  else expandRow (fun i j => address i j c d) t.2 0 (a+b) (rows a b)

def pivotAt (t : Nat × Int) : Grid :=
  place t.2 (address (t.1/4096) (t.1/16%16) (t.1/256%16) (t.1%16))

def small (g : Grid) : Bool :=
  g.all fun t => Nat.ble (t.1/4096+t.1/256%16+t.1/16%16+t.1%16) 14

def change (right : Bool) (g : Grid) := parts (changeAt right) g

def pivot (g : Grid) := parts pivotAt g

end D4.Kernel.Pack
