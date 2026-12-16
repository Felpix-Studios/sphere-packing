import CountGramSound
import CreditMatrixSet6G0Small
import CreditMatrixSet6G1Small
import CreditMatrixSet6G2Small
import CreditMatrixSet6G3Small

namespace D4.Pin.Charge.Quartet.G6
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
theorem M0_psd : D4.Zonal.PSD (Finset.range 16) (fun i j => (D4.Gram.entry 202 M0 i j : ℝ)) :=
  D4.Gram.psd (p:=M0_params) (G:=M0) (Z:=M0_root) M0_shape (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M0_part0 M0_part4) (D4.Gram.join (k:=4) (m:=4) M0_part8 M0_part12))

#print axioms M0_psd
theorem M1_psd : D4.Zonal.PSD (Finset.range 29) (fun i j => (D4.Gram.entry 202 M1 i j : ℝ)) :=
  D4.Gram.psd (p:=M1_params) (G:=M1) (Z:=M1_root) M1_shape (D4.Gram.join (k:=16) (m:=13) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M1_part0 M1_part4) (D4.Gram.join (k:=4) (m:=4) M1_part8 M1_part12)) (D4.Gram.join (k:=8) (m:=5) (D4.Gram.join (k:=4) (m:=4) M1_part16 M1_part20) (D4.Gram.join (k:=4) (m:=1) M1_part24 M1_part28)))

#print axioms M1_psd
theorem M2_psd : D4.Zonal.PSD (Finset.range 24) (fun i j => (D4.Gram.entry 202 M2 i j : ℝ)) :=
  D4.Gram.psd (p:=M2_params) (G:=M2) (Z:=M2_root) M2_shape (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M2_part0 (D4.Gram.join (k:=4) (m:=4) M2_part4 M2_part8)) (D4.Gram.join (k:=4) (m:=8) M2_part12 (D4.Gram.join (k:=4) (m:=4) M2_part16 M2_part20)))

#print axioms M2_psd
theorem M3_psd : D4.Zonal.PSD (Finset.range 22) (fun i j => (D4.Gram.entry 202 M3 i j : ℝ)) :=
  D4.Gram.psd (p:=M3_params) (G:=M3) (Z:=M3_root) M3_shape (D4.Gram.join (k:=12) (m:=10) (D4.Gram.join (k:=4) (m:=8) M3_part0 (D4.Gram.join (k:=4) (m:=4) M3_part4 M3_part8)) (D4.Gram.join (k:=4) (m:=6) M3_part12 (D4.Gram.join (k:=4) (m:=2) M3_part16 M3_part20)))

#print axioms M3_psd
end D4.Pin.Charge.Quartet.G6
