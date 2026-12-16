import CountSeedCode

/-!
## Horner evaluation of a vector of homogeneous polynomials

Each leaf contributes an integer times one coordinate. Products by
variables supply the homogeneous degree. An index beyond the last
variable denotes the constant one. A mask restricts a branch to a chosen
set of columns. This restriction is used by both interpretations of
the same syntax tree.
-/

namespace D4.Seed

def rank : Nat → List Nat → Nat
  | _, [] => 0
  | d, e :: es =>
    let tail := d - e
    let off := if Nat.beq tail 0 then 0 else slots (Nat.succ es.length) (tail - 1)
    rank tail es + off

def inc : List Nat → Nat → List Nat
  | [], _ => []
  | e::es, 0 => Nat.succ e :: es
  | e::es, i+1 => e :: inc es i

inductive Plan where
  | term (i : Nat) (c : Int)
  | add (p q : Plan)
  | mul (j : Nat) (p : Plan)
  | keep (mask : Nat) (p : Plan)

namespace Plan

def mass : Plan → Nat
  | .term _ c => c.natAbs
  | .add p q => Nat.add p.mass q.mass
  | .mul _ p => p.mass
  | .keep _ p => p.mass

def column (w d i : Nat) : Plan → Nat → List Nat → Int
  | .term j c, 0, es =>
    if Nat.beq j i then Int.shiftLeft c (Nat.mul w (rank d es)) else 0
  | .term .., _+1, _ => 0
  | .add p q, t, es => Int.add (p.column w d i t es) (q.column w d i t es)
  | .mul _ _, 0, _ => 0
  | .mul j p, t+1, es => p.column w d i t (inc es j)
  | .keep m p, t, es =>
    if Nat.testBit m i then p.column w d i t es else 0

def restrict (r : Nat → Int) (m i : Nat) := if Nat.testBit m i then r i else 0

def output (w n s : Nat) : Plan → Nat → (Nat → Int) → Int
  | .term i c, 0, r => Int.mul c (r i)
  | .term .., _+1, _ => 0
  | .add p q, t, r => Int.add (p.output w n s t r) (q.output w n s t r)
  | .mul _ _, 0, _ => 0
  | .mul j p, t+1, r => bump w n j (Nat.add s t) (p.output w n s t r)
  | .keep m p, t, r => p.output w n s t (restrict r m)

end Plan
end D4.Seed
