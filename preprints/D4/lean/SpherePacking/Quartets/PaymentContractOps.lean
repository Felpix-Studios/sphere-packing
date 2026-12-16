import CountSeedPlan
import PaymentShortOps

/-! Evaluating a homogeneous Horner plan with one input. The representation
of every intermediate is biased by its current bound. -/
namespace D4.Seed.Plan
open Unsigned

def act (w n s b : Nat) (z : Int) : Plan → Nat → Nat
  | .term i c, 0 =>
    enc w (Nat.mul c.natAbs b) n s (if Nat.beq i 0 then Int.mul c z else 0)
  | .term _ c, t+1 => fill w (Nat.mul c.natAbs b) n (Nat.add s (t+1))
  | .add p q, t => Nat.add (act w n s b z p t) (act w n s b z q t)
  | .mul _ p, 0 => fill w (Nat.mul p.mass b) n s
  | .mul j p, t+1 =>
    Unsigned.raise w (Nat.mul p.mass b) n j (Nat.add s t) (act w n s b z p t)
  | .keep m p, t =>
    if Nat.testBit m 0 then act w n s b z p t
    else fill w (Nat.mul p.mass b) n (Nat.add s t)

def product (w n s b : Nat) (z : Int) (p : Plan) (d : Nat) :=
  dec w (Nat.mul p.mass b) n (Nat.add s d) (act w n s b z p d)

end D4.Seed.Plan
