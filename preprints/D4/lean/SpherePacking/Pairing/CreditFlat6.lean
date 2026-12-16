import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CreditSet6
import CreditDataG6
import CreditRunG6B0
import CreditRunG6B1
import CreditRunG6B2
import CreditRunG6B3
import CreditRunG6B4
import CreditRunG6B5
import CreditRunG6B6
import CreditRunG6B7
import CreditRunG6B8
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G6
open D4.Seed
noncomputable section
namespace B0
open D4.Credit.Basis.D4B0
theorem positive_piece : Nonnegative 256 8 298619585044423187706115187373777740242246973951719539281052171239424 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 16 = true := C0
  have row : rangeOK (walkOK M0 16 V R) 0 16 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 16 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B0
namespace B1
open D4.Credit.Basis.D4B1
theorem positive_piece : Nonnegative 256 8 955452348181214361141029926036830226615195683964944346174189738131456 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 16 = true := C0
  have row : rangeOK (walkOK M0 16 V R) 0 16 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 16 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B1
namespace B2
open D4.Credit.Basis.D4B2
theorem positive_piece : Nonnegative 256 8 104496121408125868501009162969121986468423658411194855642090067460096 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 16 = true := C0
  have row : rangeOK (walkOK M0 16 V R) 0 16 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 16 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B2
namespace B3
open D4.Credit.Basis.D4B3
theorem positive_piece : Nonnegative 256 8 1041722552580346053792997746283225269387210875665406864953606234177536 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 29 = true := (merge (k:=16) (m:=13) C0 C16)
  have row : rangeOK (walkOK M1 29 V R) 0 29 = true := (merge (k:=16) (m:=13) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 29 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B3
namespace B4
open D4.Credit.Basis.D4B4
theorem positive_piece : Nonnegative 256 8 2074479779268197181616069412346434634216836437808892374219240490663936 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 29 = true := (merge (k:=16) (m:=13) C0 C16)
  have row : rangeOK (walkOK M1 29 V R) 0 29 = true := (merge (k:=16) (m:=13) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 29 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B4
namespace B5
open D4.Credit.Basis.D4B5
theorem positive_piece : Nonnegative 256 8 577407549164011200192178686159374292198442015250823174049026906521600 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 29 = true := (merge (k:=16) (m:=13) C0 C16)
  have row : rangeOK (walkOK M1 29 V R) 0 29 = true := (merge (k:=16) (m:=13) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 29 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B5
namespace B6
open D4.Credit.Basis.D4B6
theorem positive_piece : Nonnegative 256 8 234148716488578334974483494801180747457023382736195880235053669679104 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 24 = true := (merge (k:=16) (m:=8) C0 C16)
  have row : rangeOK (walkOK M2 24 V R) 0 24 = true := (merge (k:=16) (m:=8) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 24 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B6
namespace B7
open D4.Credit.Basis.D4B7
theorem positive_piece : Nonnegative 256 8 66386235860566736564700076701093748773023495763121146006936282464256 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 24 = true := (merge (k:=16) (m:=8) C0 C16)
  have row : rangeOK (walkOK M2 24 V R) 0 24 = true := (merge (k:=16) (m:=8) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 24 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B7
namespace B8
open D4.Credit.Basis.D4B8
theorem positive_piece : Nonnegative 256 8 39422998184301454357948751675709003398376385868849306366105974996992 y0 := by
  have col : rangeOK (colOK 256 4 P0 V) 0 22 = true := (merge (k:=16) (m:=6) C0 C16)
  have row : rangeOK (walkOK M3 22 V R) 0 22 = true := (merge (k:=16) (m:=6) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 4 bias 4 (rvec 22 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B8
def totalWord : ℤ := ((((↑(9:ℕ)*B0.y0) + (↑(3:ℕ)*B1.y0)) + ((↑(24:ℕ)*B2.y0) + (↑(16:ℕ)*B3.y0))) + (((↑(8:ℕ)*B4.y0) + (↑(24:ℕ)*B5.y0)) + ((↑(36:ℕ)*B6.y0) + ((↑(108:ℕ)*B7.y0) + (↑(144:ℕ)*B8.y0)))))
theorem nonneg : Nonnegative 256 8 ((((9*298619585044423187706115187373777740242246973951719539281052171239424) + (3*955452348181214361141029926036830226615195683964944346174189738131456)) + ((24*104496121408125868501009162969121986468423658411194855642090067460096) + (16*1041722552580346053792997746283225269387210875665406864953606234177536))) + (((8*2074479779268197181616069412346434634216836437808892374219240490663936) + (24*577407549164011200192178686159374292198442015250823174049026906521600)) + ((36*234148716488578334974483494801180747457023382736195880235053669679104) + ((108*66386235860566736564700076701093748773023495763121146006936282464256) + (144*39422998184301454357948751675709003398376385868849306366105974996992))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale B0.positive_piece 9) (Nonnegative.scale B1.positive_piece 3)) (Nonnegative.add (Nonnegative.scale B2.positive_piece 24) (Nonnegative.scale B3.positive_piece 16))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale B4.positive_piece 8) (Nonnegative.scale B5.positive_piece 24)) (Nonnegative.add (Nonnegative.scale B6.positive_piece 36) (Nonnegative.add (Nonnegative.scale B7.positive_piece 108) (Nonnegative.scale B8.positive_piece 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms total_eq
#print axioms pos
end
end D4.Pin.Charge.Quartet.G6
