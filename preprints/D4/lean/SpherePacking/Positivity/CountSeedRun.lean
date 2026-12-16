import CountSeedFixed
import CountSeedLinear

/-!
Break a Horner evaluation into independent integer equations. The predecessor
proofs record the exact inputs to each checked sum and multiplication. A
checkpoint changes the expression to its literal value by a checked equality.
-/
namespace D4.Seed

def factor (w s b j t : Nat) (z : Int) :=
  if Nat.beq j 0 then z else Unsigned.timesVar w b 6 j (Nat.add s t) z

def Run (w s b n : Nat) (r : List Int) (t : Nat) (p : Plan) (z : Int) : Prop :=
  p.fixed w 6 s b t (rvec n r) = z

namespace Run
variable {w s b n t j : Nat} {r : List Int} {p q : Plan} {z y : Int}

theorem source (w s b n : Nat) (r : List Int) (t : Nat) (p : Plan) :
    Run w s b n r t p (p.fixed w 6 s b t (rvec n r)) := rfl

theorem add (a : Run w s b n r t p z) (c : Run w s b n r t q y) :
    Run w s b n r t (.add p q) (Int.add z y) := by
  unfold Run at *
  rw [Plan.fixed,a,c]

theorem up (j : Nat) (a : Run w s b n r t p z) :
    Run w s b n r (t+1) (.mul j p) (factor w s b j t z) := by
  unfold Run at *
  rw [Plan.fixed,a]
  rfl

theorem finish (a : Run w s b n r t p z) (e : z = y) :
    Run w s b n r t p y := Eq.trans a e

#print axioms finish
#print axioms up
end Run
end D4.Seed
