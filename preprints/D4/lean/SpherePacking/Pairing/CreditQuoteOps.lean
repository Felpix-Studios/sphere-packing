import PaymentLinearStage

/-!
A loose edge contributes 2600 times its slack plus m. The integral
polynomial is (1300+m) - 1300 X - 2600 X². Its absolute coefficient
sum is 5200+m.
-/
namespace D4.Seed.MatchPrice
open Unsigned

def twice (w b d : Nat) (z : Int) :=
  up w b (d+1) (up w b d z)

def bumpAt (w b d j : Nat) (z : Int) :=
  dec w b 6 (d+1) (raise w b 6 j d (enc w b 6 d z))

def edge (w b d m j : Nat) (z : Int) :=
  let y := bumpAt w b d j z
  let l := Int.add (Int.mul (Int.ofNat (1300+m)) (up w b d z)) (Int.mul (-1300) y)
  Int.add (up w ((2600+m)*b) (d+1) l) (Int.mul (-2600) (bumpAt w b (d+1) j y))

open Lean Elab Term
elab "quoteTwice% " w:num b:num d:num id:ident : term => do
  return Stage.literal (twice w.getNat b.getNat d.getNat (← Stage.fetch id))
elab "quoteEdge% " w:num b:num d:num m:num j:num id:ident : term => do
  unless j.getNat < 6 && m.getNat ≤ 5 do throwError "bad shift index"
  return Stage.literal (edge w.getNat b.getNat d.getNat m.getNat j.getNat (← Stage.fetch id))
end D4.Seed.MatchPrice
