import CountGramSound
import CreditMatrixSet7G0Small
import CreditMatrixSet7G1Small
import CreditMatrixSet7G2Small
import CreditMatrixSet7G3Small

namespace D4.Pin.Charge.Quartet.G7
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
theorem M0_psd : D4.Zonal.PSD (Finset.range 5) (fun i j => (D4.Gram.entry 202 M0 i j : ℝ)) :=
  D4.Gram.psd (p:=M0_params) (G:=M0) (Z:=M0_root) M0_shape (D4.Gram.join (k:=4) (m:=1) M0_part0 M0_part4)

#print axioms M0_psd
theorem M1_psd : D4.Zonal.PSD (Finset.range 12) (fun i j => (D4.Gram.entry 202 M1 i j : ℝ)) :=
  D4.Gram.psd (p:=M1_params) (G:=M1) (Z:=M1_root) M1_shape (D4.Gram.join (k:=4) (m:=8) M1_part0 (D4.Gram.join (k:=4) (m:=4) M1_part4 M1_part8))

#print axioms M1_psd
theorem M2_psd : D4.Zonal.PSD (Finset.range 10) (fun i j => (D4.Gram.entry 202 M2 i j : ℝ)) :=
  D4.Gram.psd (p:=M2_params) (G:=M2) (Z:=M2_root) M2_shape (D4.Gram.join (k:=4) (m:=6) M2_part0 (D4.Gram.join (k:=4) (m:=2) M2_part4 M2_part8))

#print axioms M2_psd
theorem M3_psd : D4.Zonal.PSD (Finset.range 11) (fun i j => (D4.Gram.entry 202 M3 i j : ℝ)) :=
  D4.Gram.psd (p:=M3_params) (G:=M3) (Z:=M3_root) M3_shape (D4.Gram.join (k:=4) (m:=7) M3_part0 (D4.Gram.join (k:=4) (m:=3) M3_part4 M3_part8))

#print axioms M3_psd
end D4.Pin.Charge.Quartet.G7
