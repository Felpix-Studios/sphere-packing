import FourCreditG1C0Eval
import CountSeedFixedProof
import CountSeedRowProof
import CreditSet1
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG1C0
noncomputable section
open D4.Pin.Charge.Quartet.G1
theorem positive_piece : Nonnegative 256 16 4045696331417841408358214272383778376831107532053915852509004859179008 y11 := by
  have col : rangeOK (colOK 256 8 P11 V) 0 103 = true := (merge (k:=54) (m:=49) (merge (k:=24) (m:=30) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C0 C6) (merge (k:=6) (m:=6) C12 C18)) (merge (k:=12) (m:=18) (merge (k:=6) (m:=6) C24 C30) (merge (k:=6) (m:=12) C36 (merge (k:=6) (m:=6) C42 C48)))) (merge (k:=24) (m:=25) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C54 C60) (merge (k:=6) (m:=6) C66 C72)) (merge (k:=12) (m:=13) (merge (k:=6) (m:=6) C78 C84) (merge (k:=6) (m:=7) C90 (merge (k:=6) (m:=1) C96 C102)))))
  have row : rangeOK (walkOK M0 103 V R) 0 103 = true := (merge (k:=48) (m:=55) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) L0 L12) (merge (k:=12) (m:=12) L24 L36)) (merge (k:=24) (m:=31) (merge (k:=12) (m:=12) L48 L60) (merge (k:=12) (m:=19) L72 (merge (k:=12) (m:=7) L84 L96))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P11.fixed 256 6 8 bias 8 (rvec 103 R) = y11 := ok11
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.FourG1C0
