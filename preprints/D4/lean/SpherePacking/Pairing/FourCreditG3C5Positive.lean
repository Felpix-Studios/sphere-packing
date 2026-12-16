import FourCreditG3C5Run
import CountSeedFixedProof
import CountSeedRowProof
import CreditSet3
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG3C5
noncomputable section
open D4.Pin.Charge.Quartet.G3
theorem positive_piece : Nonnegative 256 14 1151601283123173040717897007867926013813808308875307790869906004941733888 y3 := by
  have col : rangeOK (colOK 256 7 P3 V) 0 228 = true := (merge (k:=108) (m:=120) (merge (k:=48) (m:=60) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=12) C24 C36)) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C48 C60) (merge (k:=12) (m:=24) C72 (merge (k:=12) (m:=12) C84 C96)))) (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C108 C120) (merge (k:=12) (m:=24) C132 (merge (k:=12) (m:=12) C144 C156))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C168 C180) (merge (k:=12) (m:=24) C192 (merge (k:=12) (m:=12) C204 C216)))))
  have row : rangeOK (walkOK M2 228 V R) 0 228 = true := (merge (k:=119) (m:=109) (merge (k:=51) (m:=68) (merge (k:=17) (m:=34) L0 (merge (k:=17) (m:=17) L17 L34)) (merge (k:=34) (m:=34) (merge (k:=17) (m:=17) L51 L68) (merge (k:=17) (m:=17) L85 L102))) (merge (k:=51) (m:=58) (merge (k:=17) (m:=34) L119 (merge (k:=17) (m:=17) L136 L153)) (merge (k:=34) (m:=24) (merge (k:=17) (m:=17) L170 L187) (merge (k:=17) (m:=7) L204 L221))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P3.fixed 256 6 7 bias 7 (rvec 228 R) = y3 := ok3
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.FourG3C5
