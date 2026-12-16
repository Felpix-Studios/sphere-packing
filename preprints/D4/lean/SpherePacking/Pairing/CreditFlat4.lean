import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CreditSet4
import CreditDataG4
import CreditRunG4B0
import CreditRunG4B1
import CreditRunG4B2
import CreditRunG4B3
import CreditRunG4B4
import CreditRunG4B5
import CreditRunG4B6
import CreditRunG4B7
import CreditRunG4B8
import CreditRunG4B9
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G4
open D4.Seed
noncomputable section
namespace B0
open D4.Credit.Basis.D6B0
theorem positive_piece : Nonnegative 256 12 90297473959140511864764472635130248298553876310609103396220757344256 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 29 = true := (merge (k:=16) (m:=13) C0 C16)
  have row : rangeOK (walkOK M0 29 V R) 0 29 = true := (merge (k:=16) (m:=13) L0 L16)
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 29 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B0
namespace B1
open D4.Credit.Basis.D6B1
theorem positive_piece : Nonnegative 256 12 51795210856493769732577854806902184506500934118747637699937077295054848 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) C0 (merge (k:=16) (m:=16) C16 C32)) (merge (k:=16) (m:=23) C48 (merge (k:=16) (m:=7) C64 C80)))
  have row : rangeOK (walkOK M1 87 V R) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) L0 (merge (k:=16) (m:=16) L16 L32)) (merge (k:=16) (m:=23) L48 (merge (k:=16) (m:=7) L64 L80)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 87 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B1
namespace B2
open D4.Credit.Basis.D6B2
theorem positive_piece : Nonnegative 256 12 166517024145271955365471485866573965365048907674466561358431672785174528 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) C0 (merge (k:=16) (m:=16) C16 C32)) (merge (k:=16) (m:=23) C48 (merge (k:=16) (m:=7) C64 C80)))
  have row : rangeOK (walkOK M1 87 V R) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) L0 (merge (k:=16) (m:=16) L16 L32)) (merge (k:=16) (m:=23) L48 (merge (k:=16) (m:=7) L64 L80)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 87 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B2
namespace B3
open D4.Credit.Basis.D6B3
theorem positive_piece : Nonnegative 256 12 18322200314312676745610578799820348036672114973017162919118947114549248 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) C0 (merge (k:=16) (m:=16) C16 C32)) (merge (k:=16) (m:=23) C48 (merge (k:=16) (m:=7) C64 C80)))
  have row : rangeOK (walkOK M1 87 V R) 0 87 = true := (merge (k:=48) (m:=39) (merge (k:=16) (m:=32) L0 (merge (k:=16) (m:=16) L16 L32)) (merge (k:=16) (m:=23) L48 (merge (k:=16) (m:=7) L64 L80)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 87 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B3
namespace B4
open D4.Credit.Basis.D6B4
theorem positive_piece : Nonnegative 256 12 87072218795232515843597536299808243375429888458848695112467983875702784 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=16) C32 C48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) C64 C80) (merge (k:=16) (m:=12) C96 C112)))
  have row : rangeOK (walkOK M2 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=16) L32 L48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) L64 L80) (merge (k:=16) (m:=12) L96 L112)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 124 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B4
namespace B5
open D4.Credit.Basis.D6B5
theorem positive_piece : Nonnegative 256 12 178760875120709036759767185239258803953656015156326481211072608464797696 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=16) C32 C48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) C64 C80) (merge (k:=16) (m:=12) C96 C112)))
  have row : rangeOK (walkOK M2 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=16) L32 L48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) L64 L80) (merge (k:=16) (m:=12) L96 L112)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 124 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B5
namespace B6
open D4.Credit.Basis.D6B6
theorem positive_piece : Nonnegative 256 12 51112713570152579038804959552641080663639395923122092356310257310367744 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=16) C32 C48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) C64 C80) (merge (k:=16) (m:=12) C96 C112)))
  have row : rangeOK (walkOK M2 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=16) L32 L48)) (merge (k:=32) (m:=28) (merge (k:=16) (m:=16) L64 L80) (merge (k:=16) (m:=12) L96 L112)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 124 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B6
namespace B7
open D4.Credit.Basis.D6B7
theorem positive_piece : Nonnegative 256 12 14925869960570677040544868189377046438794377302723184698576911130951680 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 95 = true := (merge (k:=48) (m:=47) (merge (k:=16) (m:=32) C0 (merge (k:=16) (m:=16) C16 C32)) (merge (k:=16) (m:=31) C48 (merge (k:=16) (m:=15) C64 C80)))
  have row : rangeOK (walkOK M3 95 V R) 0 95 = true := (merge (k:=48) (m:=47) (merge (k:=16) (m:=32) L0 (merge (k:=16) (m:=16) L16 L32)) (merge (k:=16) (m:=31) L48 (merge (k:=16) (m:=15) L64 L80)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 95 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B7
namespace B8
open D4.Credit.Basis.D6B8
theorem positive_piece : Nonnegative 256 12 4464739287856841748148867108186946338417132310544264075324464121774080 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 95 = true := (merge (k:=48) (m:=47) (merge (k:=16) (m:=32) C0 (merge (k:=16) (m:=16) C16 C32)) (merge (k:=16) (m:=31) C48 (merge (k:=16) (m:=15) C64 C80)))
  have row : rangeOK (walkOK M3 95 V R) 0 95 = true := (merge (k:=48) (m:=47) (merge (k:=16) (m:=32) L0 (merge (k:=16) (m:=16) L16 L32)) (merge (k:=16) (m:=31) L48 (merge (k:=16) (m:=15) L64 L80)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 95 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B8
namespace B9
open D4.Credit.Basis.D6B9
theorem positive_piece : Nonnegative 256 12 1381907891274807403850080359265123412888541441846005437879068647227392 y0 := by
  have col : rangeOK (colOK 256 6 P0 V) 0 72 = true := (merge (k:=32) (m:=40) (merge (k:=16) (m:=16) C0 C16) (merge (k:=16) (m:=24) C32 (merge (k:=16) (m:=8) C48 C64)))
  have row : rangeOK (walkOK M4 72 V R) 0 72 = true := (merge (k:=32) (m:=40) (merge (k:=16) (m:=16) L0 L16) (merge (k:=16) (m:=24) L32 (merge (k:=16) (m:=8) L48 L64)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) M4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 256 6 6 bias 6 (rvec 72 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end B9
def totalWord : ℤ := ((((↑(144:ℕ)*B0.y0) + (↑(9:ℕ)*B1.y0)) + ((↑(3:ℕ)*B2.y0) + ((↑(24:ℕ)*B3.y0) + (↑(16:ℕ)*B4.y0)))) + (((↑(8:ℕ)*B5.y0) + (↑(24:ℕ)*B6.y0)) + ((↑(36:ℕ)*B7.y0) + ((↑(108:ℕ)*B8.y0) + (↑(144:ℕ)*B9.y0)))))
theorem nonneg : Nonnegative 256 12 ((((144*90297473959140511864764472635130248298553876310609103396220757344256) + (9*51795210856493769732577854806902184506500934118747637699937077295054848)) + ((3*166517024145271955365471485866573965365048907674466561358431672785174528) + ((24*18322200314312676745610578799820348036672114973017162919118947114549248) + (16*87072218795232515843597536299808243375429888458848695112467983875702784)))) + (((8*178760875120709036759767185239258803953656015156326481211072608464797696) + (24*51112713570152579038804959552641080663639395923122092356310257310367744)) + ((36*14925869960570677040544868189377046438794377302723184698576911130951680) + ((108*4464739287856841748148867108186946338417132310544264075324464121774080) + (144*1381907891274807403850080359265123412888541441846005437879068647227392))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale B0.positive_piece 144) (Nonnegative.scale B1.positive_piece 9)) (Nonnegative.add (Nonnegative.scale B2.positive_piece 3) (Nonnegative.add (Nonnegative.scale B3.positive_piece 24) (Nonnegative.scale B4.positive_piece 16)))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale B5.positive_piece 8) (Nonnegative.scale B6.positive_piece 24)) (Nonnegative.add (Nonnegative.scale B7.positive_piece 36) (Nonnegative.add (Nonnegative.scale B8.positive_piece 108) (Nonnegative.scale B9.positive_piece 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms total_eq
#print axioms pos
end
end D4.Pin.Charge.Quartet.G4
