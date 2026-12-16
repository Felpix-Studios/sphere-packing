import SpinLiteral
import SpinCombined

/-!
# Reading the compressed monomial witnesses

Coefficients enter here with the opposite sign. A zero test on the
resulting difference will certify the original polynomial.
-/
namespace D4.Kernel.Pack

def cell (w : Nat) (t : Six.Item) :=
  let e := t.1
  place (code w e.u e.v (-t.2)) (address e.a e.b e.c e.d)

def ready (d : Nat) (t : Six.Item) :=
  let e := t.1
  Nat.ble e.u 8 && Nat.ble e.v 8 && Nat.ble (e.a+e.b+e.c+e.d) 14 &&
    Nat.ble t.2.natAbs (Nat.shiftLeft 1 d)

def writeOut (w d : Nat) (xs : List Nat) :=
  parts (cell w) (SpinLiteral.decode d xs)

def stored (w d : Nat) (xs : List Nat) (g : Grid) :=
  (SpinLiteral.decode d xs).all (ready d) && agrees (writeOut w d xs) g

end D4.Kernel.Pack
