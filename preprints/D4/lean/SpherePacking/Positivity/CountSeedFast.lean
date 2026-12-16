import CountSeedPlan
import PaymentBumpOps

namespace D4.Seed.Plan

/-! The row bound b is fixed. Each multiplication uses the current
subtree's coefficient bound as a bias. The first variable is free. -/

def fast (w n s b : Nat) : Plan → Nat → (Nat → Int) → Int
  | .term i c, 0, r => Int.mul c (r i)
  | .term .., _+1, _ => 0
  | .add p q, t, r => Int.add (p.fast w n s b t r) (q.fast w n s b t r)
  | .mul _ _, 0, _ => 0
  | .mul j p, t+1, r =>
    let z := p.fast w n s b t r
    if Nat.beq j 0 then z else Unsigned.timesVar w (Nat.mul p.mass b) n j (Nat.add s t) z
  | .keep m p, t, r => p.fast w n s b t (restrict r m)

end D4.Seed.Plan
