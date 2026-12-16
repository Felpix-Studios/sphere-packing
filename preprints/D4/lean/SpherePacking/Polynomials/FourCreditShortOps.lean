import CountSeedRun
import PaymentShortOps

/-! Evaluate a fixed Horner plan with the final one-variable shift.
The companion proof compares integer words, independently of coefficient bounds. -/
namespace D4.Seed

def shortFactor (w n s b j t : Nat) (z : Int) :=
  if Nat.beq j 0 then z else
    Unsigned.dec w b n (Nat.succ (Nat.add s t))
      (Unsigned.raise w b n j (Nat.add s t) (Unsigned.enc w b n (Nat.add s t) z))

def shortcut (w s b j t : Nat) (z : Int) := shortFactor w 6 s b j t z

namespace Plan

def quick (w n s b : Nat) : Plan → Nat → (Nat → Int) → Int
  | .term i c, 0, r => Int.mul c (r i)
  | .term .., _+1, _ => 0
  | .add p q, t, r => Int.add (p.quick w n s b t r) (q.quick w n s b t r)
  | .mul _ _, 0, _ => 0
  | .mul j p, t+1, r => shortFactor w n s b j t (p.quick w n s b t r)
  | .keep m p, t, r => p.quick w n s b t (restrict r m)

end Plan
end D4.Seed
