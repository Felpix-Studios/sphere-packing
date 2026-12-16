import FourCreditG3C0Run
import CountSeedFixedProof
import CountSeedRowProof
import CreditSet3
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG3C0
noncomputable section
open D4.Pin.Charge.Quartet.G3
theorem positive_piece : Nonnegative 256 14 685655832338968748770811717607022677155852557119629000174517639708672 y2 := by
  have col : rangeOK (colOK 256 7 P2 V) 0 57 = true := (merge (k:=24) (m:=33) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=21) C24 (merge (k:=12) (m:=9) C36 C48)))
  have row : rangeOK (walkOK M0 57 V R) 0 57 = true := (merge (k:=24) (m:=33) L0 (merge (k:=24) (m:=9) L24 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P2.fixed 256 6 7 bias 7 (rvec 57 R) = y2 := ok2
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.FourG3C0
