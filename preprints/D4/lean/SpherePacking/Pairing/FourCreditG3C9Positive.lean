import FourCreditG3C9Run
import CountSeedFixedProof
import CountSeedRowProof
import CreditSet3
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG3C9
noncomputable section
open D4.Pin.Charge.Quartet.G3
theorem positive_piece : Nonnegative 256 14 6397721718864849091898520181782978763372877045583358508699391885312000 y3 := by
  have col : rangeOK (colOK 256 7 P3 V) 0 120 = true := (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=24) C24 (merge (k:=12) (m:=12) C36 C48))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C60 C72) (merge (k:=12) (m:=24) C84 (merge (k:=12) (m:=12) C96 C108))))
  have row : rangeOK (walkOK M4 120 V R) 0 120 = true := (merge (k:=48) (m:=72) (merge (k:=24) (m:=24) L0 L24) (merge (k:=24) (m:=48) L48 (merge (k:=24) (m:=24) L72 L96)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P3.fixed 256 6 7 bias 7 (rvec 120 R) = y3 := ok3
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.FourG3C9
