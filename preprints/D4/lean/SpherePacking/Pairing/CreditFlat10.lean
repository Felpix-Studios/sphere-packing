import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CreditSet10
import CreditDataG10
import CreditRunG10B0
import CreditRunG10B1
import CreditRunG10B2
import CreditRunG10B3
import CreditRunG10B4
import CreditRunG10B5
import CreditRunG10B6
import CreditRunG10B7
import CreditRunG10B8
import CreditRunG10B9
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G10
open D4.Seed
noncomputable section
namespace B0
open D4.Credit.Basis.D5B0
theorem positive_piece : Nonnegative 256 10 8134140402978051767882551411676622883755909067793193659498011557888 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 13 = true := C0
  have row : rangeOK (walkOK M0 13 V R) 0 13 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 13 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B0
namespace B1
open D4.Credit.Basis.D5B1
theorem positive_piece : Nonnegative 256 10 4745125036901588651701863082048806077713665588368897916139750356418560 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 40 = true := (merge (k:=16) (m:=24) C0 (merge (k:=16) (m:=8) C16 C32))
  have row : rangeOK (walkOK M1 40 V R) 0 40 = true := (merge (k:=16) (m:=24) L0 (merge (k:=16) (m:=8) L16 L32))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 40 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B1
namespace B2
open D4.Credit.Basis.D5B2
theorem positive_piece : Nonnegative 256 10 15259899158184095261072116158590275804553347769767473242937362019778560 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 40 = true := (merge (k:=16) (m:=24) C0 (merge (k:=16) (m:=8) C16 C32))
  have row : rangeOK (walkOK M1 40 V R) 0 40 = true := (merge (k:=16) (m:=24) L0 (merge (k:=16) (m:=8) L16 L32))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 40 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B2
namespace B3
open D4.Credit.Basis.D5B3
theorem positive_piece : Nonnegative 256 10 1679735165874880430846897928977499788862639228478422408455918463221760 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 40 = true := (merge (k:=16) (m:=24) C0 (merge (k:=16) (m:=8) C16 C32))
  have row : rangeOK (walkOK M1 40 V R) 0 40 = true := (merge (k:=16) (m:=24) L0 (merge (k:=16) (m:=8) L16 L32))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 40 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B3
namespace B4
open D4.Credit.Basis.D5B4
theorem positive_piece : Nonnegative 256 10 11034195632507040997267555168991131634758631006059345177943355477196800 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=15) C32 C48))
  have row : rangeOK (walkOK M2 63 V R) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=15) L32 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 63 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B4
namespace B5
open D4.Credit.Basis.D5B5
theorem positive_piece : Nonnegative 256 10 22270969125377826005234053324675750870516873501694857168666075292762112 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=15) C32 C48))
  have row : rangeOK (walkOK M2 63 V R) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=15) L32 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 63 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B5
namespace B6
open D4.Credit.Basis.D5B6
theorem positive_piece : Nonnegative 256 10 6273499288823556605364157248253359259050720349614948297655478692872192 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=15) C32 C48))
  have row : rangeOK (walkOK M2 63 V R) 0 63 = true := (merge (k:=32) (m:=31) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=15) L32 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 63 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B6
namespace B7
open D4.Credit.Basis.D5B7
theorem positive_piece : Nonnegative 256 10 2132656181516149090934947809053454121982874818654401181892964725555200 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 50 = true := (merge (k:=32) (m:=18) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=2) C32 C48))
  have row : rangeOK (walkOK M3 50 V R) 0 50 = true := (merge (k:=32) (m:=18) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=2) L32 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 50 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B7
namespace B8
open D4.Credit.Basis.D5B8
theorem positive_piece : Nonnegative 256 10 622741199718210426653548087138829298610716388349028299284281085132800 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 50 = true := (merge (k:=32) (m:=18) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=2) C32 C48))
  have row : rangeOK (walkOK M3 50 V R) 0 50 = true := (merge (k:=32) (m:=18) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=2) L32 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 50 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B8
namespace B9
open D4.Credit.Basis.D5B9
theorem positive_piece : Nonnegative 256 10 236952656254253670070315562288258472717513964651235500322199699456000 y0 := by
  have col : rangeOK (colOK 256 5 P0 V) 0 40 = true := (merge (k:=16) (m:=24) C0 (merge (k:=16) (m:=8) C16 C32))
  have row : rangeOK (walkOK M4 40 V R) 0 40 = true := (merge (k:=16) (m:=24) L0 (merge (k:=16) (m:=8) L16 L32))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 5 bias 5 (rvec 40 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B9
def totalWord : ℤ := ((((↑(144:ℕ)*B0.y0) + (↑(9:ℕ)*B1.y0)) + ((↑(3:ℕ)*B2.y0) + ((↑(24:ℕ)*B3.y0) + (↑(16:ℕ)*B4.y0)))) + (((↑(8:ℕ)*B5.y0) + (↑(24:ℕ)*B6.y0)) + ((↑(36:ℕ)*B7.y0) + ((↑(108:ℕ)*B8.y0) + (↑(144:ℕ)*B9.y0)))))
theorem nonneg : Nonnegative 256 10 ((((144*8134140402978051767882551411676622883755909067793193659498011557888) + (9*4745125036901588651701863082048806077713665588368897916139750356418560)) + ((3*15259899158184095261072116158590275804553347769767473242937362019778560) + ((24*1679735165874880430846897928977499788862639228478422408455918463221760) + (16*11034195632507040997267555168991131634758631006059345177943355477196800)))) + (((8*22270969125377826005234053324675750870516873501694857168666075292762112) + (24*6273499288823556605364157248253359259050720349614948297655478692872192)) + ((36*2132656181516149090934947809053454121982874818654401181892964725555200) + ((108*622741199718210426653548087138829298610716388349028299284281085132800) + (144*236952656254253670070315562288258472717513964651235500322199699456000))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale B0.positive_piece 144) (Nonnegative.scale B1.positive_piece 9)) (Nonnegative.add (Nonnegative.scale B2.positive_piece 3) (Nonnegative.add (Nonnegative.scale B3.positive_piece 24) (Nonnegative.scale B4.positive_piece 16)))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale B5.positive_piece 8) (Nonnegative.scale B6.positive_piece 24)) (Nonnegative.add (Nonnegative.scale B7.positive_piece 36) (Nonnegative.add (Nonnegative.scale B8.positive_piece 108) (Nonnegative.scale B9.positive_piece 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms total_eq
#print axioms pos
end
end D4.Pin.Charge.Quartet.G10
