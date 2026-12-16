import WordSquareCalc

/-! Rectangular coefficient tables with explicit positive denominators. -/
namespace D4.Radial.Cube
open Credit.Triple
open Credit.Triple.Squares

structure Table where
  nx : Nat
  ny : Nat
  nz : Nat
  bits : Nat
  word : Nat
  base : Nat

namespace Table
def pick (s : Table) (n t : Nat) := Nat.mod t (Nat.shiftLeft 1 (Nat.mul (s.bits+1) n))
def tail (s : Table) (n t : Nat) := Nat.shiftRight t (Nat.mul (s.bits+1) n)

def strip (s : Table) (w t : Nat) :=
  row w s.bits ⟨1,0,0⟩ s.nx (s.pick (s.nx+1) t)

def layer (s : Table) (w : Nat) : Nat → Nat → Code
  | 0, t => s.strip w t
  | n+1, t => (s.strip w t).plusCode
    (shift w ⟨0,1,0⟩ (s.layer w n (s.tail (s.nx+1) t)))

def area (s : Table) := (s.nx+1)*(s.ny+1)
def slice (s : Table) (w t : Nat) := s.layer w s.ny (s.pick s.area t)

def raw (s : Table) (w : Nat) : Nat → Nat → Code
  | 0, t => s.slice w t
  | n+1, t => (s.slice w t).plusCode
    (shift w ⟨0,0,1⟩ (s.raw w n (s.tail s.area t)))

def read (s : Table) (w : Nat) := (⟨s.raw w s.nz s.word,s.base+1⟩ : Q)
end Table
end D4.Radial.Cube
