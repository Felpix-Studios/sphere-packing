import CountGramSound
import CreditMatrixSet10G0Small
import CreditMatrixSet10G1Small
import CreditMatrixSet10G2Small
import CreditMatrixSet10G3Small
import CreditMatrixSet10G4Small

namespace D4.Pin.Charge.Quartet.G10
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
theorem M0_psd : D4.Zonal.PSD (Finset.range 13) (fun i j => (D4.Gram.entry 202 M0 i j : ℝ)) :=
  D4.Gram.psd (p:=M0_params) (G:=M0) (Z:=M0_root) M0_shape (D4.Gram.join (k:=8) (m:=5) (D4.Gram.join (k:=4) (m:=4) M0_part0 M0_part4) (D4.Gram.join (k:=4) (m:=1) M0_part8 M0_part12))

#print axioms M0_psd
theorem M1_psd : D4.Zonal.PSD (Finset.range 40) (fun i j => (D4.Gram.entry 202 M1 i j : ℝ)) :=
  D4.Gram.psd (p:=M1_params) (G:=M1) (Z:=M1_root) M1_shape (D4.Gram.join (k:=20) (m:=20) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M1_part0 M1_part4) (D4.Gram.join (k:=4) (m:=8) M1_part8 (D4.Gram.join (k:=4) (m:=4) M1_part12 M1_part16))) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M1_part20 M1_part24) (D4.Gram.join (k:=4) (m:=8) M1_part28 (D4.Gram.join (k:=4) (m:=4) M1_part32 M1_part36))))

#print axioms M1_psd
theorem M2_psd : D4.Zonal.PSD (Finset.range 63) (fun i j => (D4.Gram.entry 202 M2 i j : ℝ)) :=
  D4.Gram.psd (p:=M2_params) (G:=M2) (Z:=M2_root) M2_shape (D4.Gram.join (k:=32) (m:=31) (D4.Gram.join (k:=16) (m:=16) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part0 M2_part4) (D4.Gram.join (k:=4) (m:=4) M2_part8 M2_part12)) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part16 M2_part20) (D4.Gram.join (k:=4) (m:=4) M2_part24 M2_part28))) (D4.Gram.join (k:=16) (m:=15) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part32 M2_part36) (D4.Gram.join (k:=4) (m:=4) M2_part40 M2_part44)) (D4.Gram.join (k:=8) (m:=7) (D4.Gram.join (k:=4) (m:=4) M2_part48 M2_part52) (D4.Gram.join (k:=4) (m:=3) M2_part56 M2_part60))))

#print axioms M2_psd
theorem M3_psd : D4.Zonal.PSD (Finset.range 50) (fun i j => (D4.Gram.entry 202 M3 i j : ℝ)) :=
  D4.Gram.psd (p:=M3_params) (G:=M3) (Z:=M3_root) M3_shape (D4.Gram.join (k:=24) (m:=26) (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M3_part0 (D4.Gram.join (k:=4) (m:=4) M3_part4 M3_part8)) (D4.Gram.join (k:=4) (m:=8) M3_part12 (D4.Gram.join (k:=4) (m:=4) M3_part16 M3_part20))) (D4.Gram.join (k:=12) (m:=14) (D4.Gram.join (k:=4) (m:=8) M3_part24 (D4.Gram.join (k:=4) (m:=4) M3_part28 M3_part32)) (D4.Gram.join (k:=8) (m:=6) (D4.Gram.join (k:=4) (m:=4) M3_part36 M3_part40) (D4.Gram.join (k:=4) (m:=2) M3_part44 M3_part48))))

#print axioms M3_psd
theorem M4_psd : D4.Zonal.PSD (Finset.range 40) (fun i j => (D4.Gram.entry 202 M4 i j : ℝ)) :=
  D4.Gram.psd (p:=M4_params) (G:=M4) (Z:=M4_root) M4_shape (D4.Gram.join (k:=20) (m:=20) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M4_part0 M4_part4) (D4.Gram.join (k:=4) (m:=8) M4_part8 (D4.Gram.join (k:=4) (m:=4) M4_part12 M4_part16))) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M4_part20 M4_part24) (D4.Gram.join (k:=4) (m:=8) M4_part28 (D4.Gram.join (k:=4) (m:=4) M4_part32 M4_part36))))

#print axioms M4_psd
end D4.Pin.Charge.Quartet.G10
