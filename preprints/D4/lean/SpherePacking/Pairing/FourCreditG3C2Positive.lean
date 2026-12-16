import FourCreditG3C2Run
import CountSeedFixedProof
import CountSeedRowProof
import CreditSet3
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG3C2
noncomputable section
open D4.Pin.Charge.Quartet.G3
theorem positive_piece : Nonnegative 256 14 1291023455967043073862842956192759862320757193755709642744112260952621056 y3 := by
  have col : rangeOK (colOK 256 7 P3 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK M1 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P3.fixed 256 6 7 bias 7 (rvec 171 R) = y3 := ok3
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.FourG3C2
