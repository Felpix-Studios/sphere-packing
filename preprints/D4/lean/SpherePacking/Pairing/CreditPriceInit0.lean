import CreditPremium
import PaymentCreditSums

namespace D4.Pin.Charge.Quartet.Trade
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def a00 : ℤ := widenWord% 256 320 42404329554681223909999140017830044379859613525014854994918548831022874624 14 G3.symmetricWord
theorem a00_ok : Unsigned.widen 256 320 42404329554681223909999140017830044379859613525014854994918548831022874624 6 14 G3.symmetricWord = a00 := by decide +kernel

theorem a00_rep (s : Points) : Rep 320 s.list 14 42404329554681223909999140017830044379859613525014854994918548831022874624 a00 ((24:ℝ)*(520647926339912849275595717918536683217193769985624878637645824:ℕ) * values edge s 0) := by
  have t := Unsigned.widen_rep (G3.symmetric s.x s.y s.z s.u s.v s.w) (by decide) 320
  rw [show [s.x,s.y,s.z,s.u,s.v,s.w].length = 6 from rfl,
    show 24*2^240 = 42404329554681223909999140017830044379859613525014854994918548831022874624 from by decide, a00_ok,
    show G3.coeff.d = 520647926339912849275595717918536683217193769985624878637645824 from rfl] at t
  exact t

#print axioms a00_rep
end
end D4.Pin.Charge.Quartet.Trade
