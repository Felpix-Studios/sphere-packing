import CountGramSound
import CreditMatrixSet2G0Small
import CreditMatrixSet2G1Small
import CreditMatrixSet2G2Small
import CreditMatrixSet2G3Small
import CreditMatrixSet2G4Small

namespace D4.Pin.Charge.Quartet.G2
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
theorem M0_psd : D4.Zonal.PSD (Finset.range 29) (fun i j => (D4.Gram.entry 202 M0 i j : ℝ)) :=
  D4.Gram.psd (p:=M0_params) (G:=M0) (Z:=M0_root) M0_shape (D4.Gram.join (k:=16) (m:=13) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M0_part0 M0_part4) (D4.Gram.join (k:=4) (m:=4) M0_part8 M0_part12)) (D4.Gram.join (k:=8) (m:=5) (D4.Gram.join (k:=4) (m:=4) M0_part16 M0_part20) (D4.Gram.join (k:=4) (m:=1) M0_part24 M0_part28)))

#print axioms M0_psd
theorem M1_psd : D4.Zonal.PSD (Finset.range 87) (fun i j => (D4.Gram.entry 202 M1 i j : ℝ)) :=
  D4.Gram.psd (p:=M1_params) (G:=M1) (Z:=M1_root) M1_shape (D4.Gram.join (k:=44) (m:=43) (D4.Gram.join (k:=20) (m:=24) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M1_part0 M1_part4) (D4.Gram.join (k:=4) (m:=8) M1_part8 (D4.Gram.join (k:=4) (m:=4) M1_part12 M1_part16))) (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M1_part20 (D4.Gram.join (k:=4) (m:=4) M1_part24 M1_part28)) (D4.Gram.join (k:=4) (m:=8) M1_part32 (D4.Gram.join (k:=4) (m:=4) M1_part36 M1_part40)))) (D4.Gram.join (k:=20) (m:=23) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M1_part44 M1_part48) (D4.Gram.join (k:=4) (m:=8) M1_part52 (D4.Gram.join (k:=4) (m:=4) M1_part56 M1_part60))) (D4.Gram.join (k:=12) (m:=11) (D4.Gram.join (k:=4) (m:=8) M1_part64 (D4.Gram.join (k:=4) (m:=4) M1_part68 M1_part72)) (D4.Gram.join (k:=4) (m:=7) M1_part76 (D4.Gram.join (k:=4) (m:=3) M1_part80 M1_part84)))))

#print axioms M1_psd
theorem M2_psd : D4.Zonal.PSD (Finset.range 124) (fun i j => (D4.Gram.entry 202 M2 i j : ℝ)) :=
  D4.Gram.psd (p:=M2_params) (G:=M2) (Z:=M2_root) M2_shape (D4.Gram.join (k:=60) (m:=64) (D4.Gram.join (k:=28) (m:=32) (D4.Gram.join (k:=12) (m:=16) (D4.Gram.join (k:=4) (m:=8) M2_part0 (D4.Gram.join (k:=4) (m:=4) M2_part4 M2_part8)) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part12 M2_part16) (D4.Gram.join (k:=4) (m:=4) M2_part20 M2_part24))) (D4.Gram.join (k:=16) (m:=16) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part28 M2_part32) (D4.Gram.join (k:=4) (m:=4) M2_part36 M2_part40)) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part44 M2_part48) (D4.Gram.join (k:=4) (m:=4) M2_part52 M2_part56)))) (D4.Gram.join (k:=32) (m:=32) (D4.Gram.join (k:=16) (m:=16) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part60 M2_part64) (D4.Gram.join (k:=4) (m:=4) M2_part68 M2_part72)) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part76 M2_part80) (D4.Gram.join (k:=4) (m:=4) M2_part84 M2_part88))) (D4.Gram.join (k:=16) (m:=16) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part92 M2_part96) (D4.Gram.join (k:=4) (m:=4) M2_part100 M2_part104)) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M2_part108 M2_part112) (D4.Gram.join (k:=4) (m:=4) M2_part116 M2_part120)))))

#print axioms M2_psd
theorem M3_psd : D4.Zonal.PSD (Finset.range 95) (fun i j => (D4.Gram.entry 202 M3 i j : ℝ)) :=
  D4.Gram.psd (p:=M3_params) (G:=M3) (Z:=M3_root) M3_shape (D4.Gram.join (k:=48) (m:=47) (D4.Gram.join (k:=24) (m:=24) (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M3_part0 (D4.Gram.join (k:=4) (m:=4) M3_part4 M3_part8)) (D4.Gram.join (k:=4) (m:=8) M3_part12 (D4.Gram.join (k:=4) (m:=4) M3_part16 M3_part20))) (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M3_part24 (D4.Gram.join (k:=4) (m:=4) M3_part28 M3_part32)) (D4.Gram.join (k:=4) (m:=8) M3_part36 (D4.Gram.join (k:=4) (m:=4) M3_part40 M3_part44)))) (D4.Gram.join (k:=24) (m:=23) (D4.Gram.join (k:=12) (m:=12) (D4.Gram.join (k:=4) (m:=8) M3_part48 (D4.Gram.join (k:=4) (m:=4) M3_part52 M3_part56)) (D4.Gram.join (k:=4) (m:=8) M3_part60 (D4.Gram.join (k:=4) (m:=4) M3_part64 M3_part68))) (D4.Gram.join (k:=12) (m:=11) (D4.Gram.join (k:=4) (m:=8) M3_part72 (D4.Gram.join (k:=4) (m:=4) M3_part76 M3_part80)) (D4.Gram.join (k:=4) (m:=7) M3_part84 (D4.Gram.join (k:=4) (m:=3) M3_part88 M3_part92)))))

#print axioms M3_psd
theorem M4_psd : D4.Zonal.PSD (Finset.range 72) (fun i j => (D4.Gram.entry 202 M4 i j : ℝ)) :=
  D4.Gram.psd (p:=M4_params) (G:=M4) (Z:=M4_root) M4_shape (D4.Gram.join (k:=36) (m:=36) (D4.Gram.join (k:=16) (m:=20) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M4_part0 M4_part4) (D4.Gram.join (k:=4) (m:=4) M4_part8 M4_part12)) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M4_part16 M4_part20) (D4.Gram.join (k:=4) (m:=8) M4_part24 (D4.Gram.join (k:=4) (m:=4) M4_part28 M4_part32)))) (D4.Gram.join (k:=16) (m:=20) (D4.Gram.join (k:=8) (m:=8) (D4.Gram.join (k:=4) (m:=4) M4_part36 M4_part40) (D4.Gram.join (k:=4) (m:=4) M4_part44 M4_part48)) (D4.Gram.join (k:=8) (m:=12) (D4.Gram.join (k:=4) (m:=4) M4_part52 M4_part56) (D4.Gram.join (k:=4) (m:=8) M4_part60 (D4.Gram.join (k:=4) (m:=4) M4_part64 M4_part68)))))

#print axioms M4_psd
end D4.Pin.Charge.Quartet.G2
