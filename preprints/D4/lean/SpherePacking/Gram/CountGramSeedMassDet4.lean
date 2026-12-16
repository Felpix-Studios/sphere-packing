import CountGramSound
import CountGramStepsMassDet4_00
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
namespace D4.Seed.GramMassDet4
theorem G0_shape : P0.size G0 Z0 = true := by decide +kernel
theorem G0_psd : D4.Zonal.PSD (Finset.range 72)
    (fun i j => (D4.Gram.entry 202 G0 i j : ℝ)) :=
  D4.Gram.psd (p:=P0) (G:=G0) (Z:=Z0) G0_shape (D4.Gram.join (i:=0) (k:=32) (m:=40) G0_part0 (D4.Gram.join (i:=32) (k:=32) (m:=8) G0_part32 G0_part64))
#print axioms G0_psd
theorem G1_shape : P1.size G1 Z1 = true := by decide +kernel
theorem G1_psd : D4.Zonal.PSD (Finset.range 29)
    (fun i j => (D4.Gram.entry 202 G1 i j : ℝ)) :=
  D4.Gram.psd (p:=P1) (G:=G1) (Z:=Z1) G1_shape G1_part0
#print axioms G1_psd
theorem G2_shape : P2.size G2 Z2 = true := by decide +kernel
theorem G2_psd : D4.Zonal.PSD (Finset.range 95)
    (fun i j => (D4.Gram.entry 202 G2 i j : ℝ)) :=
  D4.Gram.psd (p:=P2) (G:=G2) (Z:=Z2) G2_shape (D4.Gram.join (i:=0) (k:=32) (m:=63) G2_part0 (D4.Gram.join (i:=32) (k:=32) (m:=31) G2_part32 G2_part64))
#print axioms G2_psd
theorem G3_shape : P3.size G3 Z3 = true := by decide +kernel
theorem G3_psd : D4.Zonal.PSD (Finset.range 124)
    (fun i j => (D4.Gram.entry 202 G3 i j : ℝ)) :=
  D4.Gram.psd (p:=P3) (G:=G3) (Z:=Z3) G3_shape (D4.Gram.join (i:=0) (k:=58) (m:=66) (D4.Gram.join (i:=0) (k:=29) (m:=29) G3_part0 G3_part29) (D4.Gram.join (i:=58) (k:=29) (m:=37) G3_part58 (D4.Gram.join (i:=87) (k:=29) (m:=8) G3_part87 G3_part116)))
#print axioms G3_psd
theorem G4_shape : P4.size G4 Z4 = true := by decide +kernel
theorem G4_psd : D4.Zonal.PSD (Finset.range 87)
    (fun i j => (D4.Gram.entry 202 G4 i j : ℝ)) :=
  D4.Gram.psd (p:=P4) (G:=G4) (Z:=Z4) G4_shape (D4.Gram.join (i:=0) (k:=32) (m:=55) G4_part0 (D4.Gram.join (i:=32) (k:=32) (m:=23) G4_part32 G4_part64))
#print axioms G4_psd
end D4.Seed.GramMassDet4
