import CountGramSound
import CountGramStepsMassEs1_00
import CountGramStepsMassEs1_01
import CountGramStepsMassEs1_02
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
namespace D4.Seed.GramMassEs1
theorem G0_shape : P0.size G0 Z0 = true := by decide +kernel
theorem G0_psd : D4.Zonal.PSD (Finset.range 120)
    (fun i j => (D4.Gram.entry 202 G0 i j : ℝ)) :=
  D4.Gram.psd (p:=P0) (G:=G0) (Z:=Z0) G0_shape (D4.Gram.join (i:=0) (k:=60) (m:=60) (D4.Gram.join (i:=0) (k:=30) (m:=30) G0_part0 G0_part30) (D4.Gram.join (i:=60) (k:=30) (m:=30) G0_part60 G0_part90))
#print axioms G0_psd
theorem G1_shape : P1.size G1 Z1 = true := by decide +kernel
theorem G1_psd : D4.Zonal.PSD (Finset.range 57)
    (fun i j => (D4.Gram.entry 202 G1 i j : ℝ)) :=
  D4.Gram.psd (p:=P1) (G:=G1) (Z:=Z1) G1_shape (D4.Gram.join (i:=0) (k:=32) (m:=25) G1_part0 G1_part32)
#print axioms G1_psd
theorem G2_shape : P2.size G2 Z2 = true := by decide +kernel
theorem G2_psd : D4.Zonal.PSD (Finset.range 171)
    (fun i j => (D4.Gram.entry 202 G2 i j : ℝ)) :=
  D4.Gram.psd (p:=P2) (G:=G2) (Z:=Z2) G2_shape (D4.Gram.join (i:=0) (k:=84) (m:=87) (D4.Gram.join (i:=0) (k:=42) (m:=42) (D4.Gram.join (i:=0) (k:=21) (m:=21) G2_part0 G2_part21) (D4.Gram.join (i:=42) (k:=21) (m:=21) G2_part42 G2_part63)) (D4.Gram.join (i:=84) (k:=42) (m:=45) (D4.Gram.join (i:=84) (k:=21) (m:=21) G2_part84 G2_part105) (D4.Gram.join (i:=126) (k:=21) (m:=24) G2_part126 (D4.Gram.join (i:=147) (k:=21) (m:=3) G2_part147 G2_part168))))
#print axioms G2_psd
theorem G3_shape : P3.size G3 Z3 = true := by decide +kernel
theorem G3_psd : D4.Zonal.PSD (Finset.range 228)
    (fun i j => (D4.Gram.entry 202 G3 i j : ℝ)) :=
  D4.Gram.psd (p:=P3) (G:=G3) (Z:=Z3) G3_shape (D4.Gram.join (i:=0) (k:=120) (m:=108) (D4.Gram.join (i:=0) (k:=60) (m:=60) (D4.Gram.join (i:=0) (k:=30) (m:=30) (D4.Gram.join (i:=0) (k:=15) (m:=15) G3_part0 G3_part15) (D4.Gram.join (i:=30) (k:=15) (m:=15) G3_part30 G3_part45)) (D4.Gram.join (i:=60) (k:=30) (m:=30) (D4.Gram.join (i:=60) (k:=15) (m:=15) G3_part60 G3_part75) (D4.Gram.join (i:=90) (k:=15) (m:=15) G3_part90 G3_part105))) (D4.Gram.join (i:=120) (k:=60) (m:=48) (D4.Gram.join (i:=120) (k:=30) (m:=30) (D4.Gram.join (i:=120) (k:=15) (m:=15) G3_part120 G3_part135) (D4.Gram.join (i:=150) (k:=15) (m:=15) G3_part150 G3_part165)) (D4.Gram.join (i:=180) (k:=30) (m:=18) (D4.Gram.join (i:=180) (k:=15) (m:=15) G3_part180 G3_part195) (D4.Gram.join (i:=210) (k:=15) (m:=3) G3_part210 G3_part225))))
#print axioms G3_psd
theorem G4_shape : P4.size G4 Z4 = true := by decide +kernel
theorem G4_psd : D4.Zonal.PSD (Finset.range 171)
    (fun i j => (D4.Gram.entry 202 G4 i j : ℝ)) :=
  D4.Gram.psd (p:=P4) (G:=G4) (Z:=Z4) G4_shape (D4.Gram.join (i:=0) (k:=84) (m:=87) (D4.Gram.join (i:=0) (k:=42) (m:=42) (D4.Gram.join (i:=0) (k:=21) (m:=21) G4_part0 G4_part21) (D4.Gram.join (i:=42) (k:=21) (m:=21) G4_part42 G4_part63)) (D4.Gram.join (i:=84) (k:=42) (m:=45) (D4.Gram.join (i:=84) (k:=21) (m:=21) G4_part84 G4_part105) (D4.Gram.join (i:=126) (k:=21) (m:=24) G4_part126 (D4.Gram.join (i:=147) (k:=21) (m:=3) G4_part147 G4_part168))))
#print axioms G4_psd
end D4.Seed.GramMassEs1
