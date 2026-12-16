import CountGramSound
import CountGramStepsMassOne_00
import CountGramStepsMassOne_01
import CountGramStepsMassOne_02
import CountGramStepsMassOne_03
import CountGramStepsMassOne_04
import CountGramStepsMassOne_05
import CountGramStepsMassOne_06
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
namespace D4.Seed.GramMassOne
theorem G0_shape : P0.size G0 Z0 = true := by decide +kernel
theorem G0_psd : D4.Zonal.PSD (Finset.range 195)
    (fun i j => (D4.Gram.entry 202 G0 i j : ℝ)) :=
  D4.Gram.psd (p:=P0) (G:=G0) (Z:=Z0) G0_shape (D4.Gram.join (i:=0) (k:=90) (m:=105) (D4.Gram.join (i:=0) (k:=36) (m:=54) (D4.Gram.join (i:=0) (k:=18) (m:=18) G0_part0 G0_part18) (D4.Gram.join (i:=36) (k:=18) (m:=36) G0_part36 (D4.Gram.join (i:=54) (k:=18) (m:=18) G0_part54 G0_part72))) (D4.Gram.join (i:=90) (k:=54) (m:=51) (D4.Gram.join (i:=90) (k:=18) (m:=36) G0_part90 (D4.Gram.join (i:=108) (k:=18) (m:=18) G0_part108 G0_part126)) (D4.Gram.join (i:=144) (k:=18) (m:=33) G0_part144 (D4.Gram.join (i:=162) (k:=18) (m:=15) G0_part162 G0_part180))))
#print axioms G0_psd
theorem G1_shape : P1.size G1 Z1 = true := by decide +kernel
theorem G1_psd : D4.Zonal.PSD (Finset.range 103)
    (fun i j => (D4.Gram.entry 202 G1 i j : ℝ)) :=
  D4.Gram.psd (p:=P1) (G:=G1) (Z:=Z1) G1_shape (D4.Gram.join (i:=0) (k:=64) (m:=39) (D4.Gram.join (i:=0) (k:=32) (m:=32) G1_part0 G1_part32) (D4.Gram.join (i:=64) (k:=32) (m:=7) G1_part64 G1_part96))
#print axioms G1_psd
theorem G2_shape : P2.size G2 Z2 = true := by decide +kernel
theorem G2_psd : D4.Zonal.PSD (Finset.range 292)
    (fun i j => (D4.Gram.entry 202 G2 i j : ℝ)) :=
  D4.Gram.psd (p:=P2) (G:=G2) (Z:=Z2) G2_shape (D4.Gram.join (i:=0) (k:=144) (m:=148) (D4.Gram.join (i:=0) (k:=72) (m:=72) (D4.Gram.join (i:=0) (k:=36) (m:=36) (D4.Gram.join (i:=0) (k:=12) (m:=24) G2_part0 (D4.Gram.join (i:=12) (k:=12) (m:=12) G2_part12 G2_part24)) (D4.Gram.join (i:=36) (k:=12) (m:=24) G2_part36 (D4.Gram.join (i:=48) (k:=12) (m:=12) G2_part48 G2_part60))) (D4.Gram.join (i:=72) (k:=36) (m:=36) (D4.Gram.join (i:=72) (k:=12) (m:=24) G2_part72 (D4.Gram.join (i:=84) (k:=12) (m:=12) G2_part84 G2_part96)) (D4.Gram.join (i:=108) (k:=12) (m:=24) G2_part108 (D4.Gram.join (i:=120) (k:=12) (m:=12) G2_part120 G2_part132)))) (D4.Gram.join (i:=144) (k:=72) (m:=76) (D4.Gram.join (i:=144) (k:=36) (m:=36) (D4.Gram.join (i:=144) (k:=12) (m:=24) G2_part144 (D4.Gram.join (i:=156) (k:=12) (m:=12) G2_part156 G2_part168)) (D4.Gram.join (i:=180) (k:=12) (m:=24) G2_part180 (D4.Gram.join (i:=192) (k:=12) (m:=12) G2_part192 G2_part204))) (D4.Gram.join (i:=216) (k:=36) (m:=40) (D4.Gram.join (i:=216) (k:=12) (m:=24) G2_part216 (D4.Gram.join (i:=228) (k:=12) (m:=12) G2_part228 G2_part240)) (D4.Gram.join (i:=252) (k:=24) (m:=16) (D4.Gram.join (i:=252) (k:=12) (m:=12) G2_part252 G2_part264) (D4.Gram.join (i:=276) (k:=12) (m:=4) G2_part276 G2_part288)))))
#print axioms G2_psd
theorem G3_shape : P3.size G3 Z3 = true := by decide +kernel
theorem G3_psd : D4.Zonal.PSD (Finset.range 395)
    (fun i j => (D4.Gram.entry 202 G3 i j : ℝ)) :=
  D4.Gram.psd (p:=P3) (G:=G3) (Z:=Z3) G3_shape (D4.Gram.join (i:=0) (k:=198) (m:=197) (D4.Gram.join (i:=0) (k:=99) (m:=99) (D4.Gram.join (i:=0) (k:=45) (m:=54) (D4.Gram.join (i:=0) (k:=18) (m:=27) (D4.Gram.join (i:=0) (k:=9) (m:=9) G3_part0 G3_part9) (D4.Gram.join (i:=18) (k:=9) (m:=18) G3_part18 (D4.Gram.join (i:=27) (k:=9) (m:=9) G3_part27 G3_part36))) (D4.Gram.join (i:=45) (k:=27) (m:=27) (D4.Gram.join (i:=45) (k:=9) (m:=18) G3_part45 (D4.Gram.join (i:=54) (k:=9) (m:=9) G3_part54 G3_part63)) (D4.Gram.join (i:=72) (k:=9) (m:=18) G3_part72 (D4.Gram.join (i:=81) (k:=9) (m:=9) G3_part81 G3_part90)))) (D4.Gram.join (i:=99) (k:=45) (m:=54) (D4.Gram.join (i:=99) (k:=18) (m:=27) (D4.Gram.join (i:=99) (k:=9) (m:=9) G3_part99 G3_part108) (D4.Gram.join (i:=117) (k:=9) (m:=18) G3_part117 (D4.Gram.join (i:=126) (k:=9) (m:=9) G3_part126 G3_part135))) (D4.Gram.join (i:=144) (k:=27) (m:=27) (D4.Gram.join (i:=144) (k:=9) (m:=18) G3_part144 (D4.Gram.join (i:=153) (k:=9) (m:=9) G3_part153 G3_part162)) (D4.Gram.join (i:=171) (k:=9) (m:=18) G3_part171 (D4.Gram.join (i:=180) (k:=9) (m:=9) G3_part180 G3_part189))))) (D4.Gram.join (i:=198) (k:=99) (m:=98) (D4.Gram.join (i:=198) (k:=45) (m:=54) (D4.Gram.join (i:=198) (k:=18) (m:=27) (D4.Gram.join (i:=198) (k:=9) (m:=9) G3_part198 G3_part207) (D4.Gram.join (i:=216) (k:=9) (m:=18) G3_part216 (D4.Gram.join (i:=225) (k:=9) (m:=9) G3_part225 G3_part234))) (D4.Gram.join (i:=243) (k:=27) (m:=27) (D4.Gram.join (i:=243) (k:=9) (m:=18) G3_part243 (D4.Gram.join (i:=252) (k:=9) (m:=9) G3_part252 G3_part261)) (D4.Gram.join (i:=270) (k:=9) (m:=18) G3_part270 (D4.Gram.join (i:=279) (k:=9) (m:=9) G3_part279 G3_part288)))) (D4.Gram.join (i:=297) (k:=45) (m:=53) (D4.Gram.join (i:=297) (k:=18) (m:=27) (D4.Gram.join (i:=297) (k:=9) (m:=9) G3_part297 G3_part306) (D4.Gram.join (i:=315) (k:=9) (m:=18) G3_part315 (D4.Gram.join (i:=324) (k:=9) (m:=9) G3_part324 G3_part333))) (D4.Gram.join (i:=342) (k:=27) (m:=26) (D4.Gram.join (i:=342) (k:=9) (m:=18) G3_part342 (D4.Gram.join (i:=351) (k:=9) (m:=9) G3_part351 G3_part360)) (D4.Gram.join (i:=369) (k:=9) (m:=17) G3_part369 (D4.Gram.join (i:=378) (k:=9) (m:=8) G3_part378 G3_part387))))))
#print axioms G3_psd
theorem G4_shape : P4.size G4 Z4 = true := by decide +kernel
theorem G4_psd : D4.Zonal.PSD (Finset.range 312)
    (fun i j => (D4.Gram.entry 202 G4 i j : ℝ)) :=
  D4.Gram.psd (p:=P4) (G:=G4) (Z:=Z4) G4_shape (D4.Gram.join (i:=0) (k:=154) (m:=158) (D4.Gram.join (i:=0) (k:=77) (m:=77) (D4.Gram.join (i:=0) (k:=33) (m:=44) (D4.Gram.join (i:=0) (k:=11) (m:=22) G4_part0 (D4.Gram.join (i:=11) (k:=11) (m:=11) G4_part11 G4_part22)) (D4.Gram.join (i:=33) (k:=22) (m:=22) (D4.Gram.join (i:=33) (k:=11) (m:=11) G4_part33 G4_part44) (D4.Gram.join (i:=55) (k:=11) (m:=11) G4_part55 G4_part66))) (D4.Gram.join (i:=77) (k:=33) (m:=44) (D4.Gram.join (i:=77) (k:=11) (m:=22) G4_part77 (D4.Gram.join (i:=88) (k:=11) (m:=11) G4_part88 G4_part99)) (D4.Gram.join (i:=110) (k:=22) (m:=22) (D4.Gram.join (i:=110) (k:=11) (m:=11) G4_part110 G4_part121) (D4.Gram.join (i:=132) (k:=11) (m:=11) G4_part132 G4_part143)))) (D4.Gram.join (i:=154) (k:=77) (m:=81) (D4.Gram.join (i:=154) (k:=33) (m:=44) (D4.Gram.join (i:=154) (k:=11) (m:=22) G4_part154 (D4.Gram.join (i:=165) (k:=11) (m:=11) G4_part165 G4_part176)) (D4.Gram.join (i:=187) (k:=22) (m:=22) (D4.Gram.join (i:=187) (k:=11) (m:=11) G4_part187 G4_part198) (D4.Gram.join (i:=209) (k:=11) (m:=11) G4_part209 G4_part220))) (D4.Gram.join (i:=231) (k:=44) (m:=37) (D4.Gram.join (i:=231) (k:=22) (m:=22) (D4.Gram.join (i:=231) (k:=11) (m:=11) G4_part231 G4_part242) (D4.Gram.join (i:=253) (k:=11) (m:=11) G4_part253 G4_part264)) (D4.Gram.join (i:=275) (k:=22) (m:=15) (D4.Gram.join (i:=275) (k:=11) (m:=11) G4_part275 G4_part286) (D4.Gram.join (i:=297) (k:=11) (m:=4) G4_part297 G4_part308)))))
#print axioms G4_psd
end D4.Seed.GramMassOne
