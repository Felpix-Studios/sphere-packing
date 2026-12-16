import FourCreditG1C5Rows
import CountSeedNext
import FourCreditShortProof
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG1C5
noncomputable section
open D4.Pin.Charge.Quartet.G1
def y0 : Int := seedEval% 256 8 6 P0 R
def e0 : Int := (S1.quick 256 6 8 bias 6 (rvec 395 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 8 bias 395 R 6 P0 y0 :=
  (Run.quickSource 256 8 bias 395 R 6 S1).finish eq0
def y1 : Int := seedNext% 256 8 7 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 256 6 8 bias 7 (rvec 395 R)) (Int.add (S4.quick 256 6 8 bias 7 (rvec 395 R)) (shortcut 256 8 bias 5 6 (Int.add (S5.quick 256 6 8 bias 6 (rvec 395 R)) (Int.add (S6.quick 256 6 8 bias 6 (rvec 395 R)) y0)))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 256 8 bias 395 R 7 P1 y1 :=
  (Run.add (Run.quickSource 256 8 bias 395 R 7 S3) (Run.add (Run.quickSource 256 8 bias 395 R 7 S4) (Run.quickUp 5 (Run.add (Run.quickSource 256 8 bias 395 R 6 S5) (Run.add (Run.quickSource 256 8 bias 395 R 6 S6) ok0))))).finish eq1
def y2 : Int := seedEval% 256 8 6 P2 R
def e2 : Int := (S8.quick 256 6 8 bias 6 (rvec 395 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 256 8 bias 395 R 6 P2 y2 :=
  (Run.quickSource 256 8 bias 395 R 6 S8).finish eq2
def y3 : Int := seedEval% 256 8 5 P3 R
def e3 : Int := (S10.quick 256 6 8 bias 5 (rvec 395 R))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 256 8 bias 395 R 5 P3 y3 :=
  (Run.quickSource 256 8 bias 395 R 5 S10).finish eq3
def y4 : Int := seedNext% 256 8 6 P4 R [P3] [y3]
def e4 : Int := (Int.add (S12.quick 256 6 8 bias 6 (rvec 395 R)) (shortcut 256 8 bias 6 5 (Int.add (S13.quick 256 6 8 bias 5 (rvec 395 R)) (Int.add (S14.quick 256 6 8 bias 5 (rvec 395 R)) y3))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 256 8 bias 395 R 6 P4 y4 :=
  (Run.add (Run.quickSource 256 8 bias 395 R 6 S12) (Run.quickUp 6 (Run.add (Run.quickSource 256 8 bias 395 R 5 S13) (Run.add (Run.quickSource 256 8 bias 395 R 5 S14) ok3)))).finish eq4
def y5 : Int := seedNext% 256 8 7 P5 R [P2,P4] [y2,y4]
def e5 : Int := (Int.add (shortcut 256 8 bias 5 6 (Int.add (S16.quick 256 6 8 bias 6 (rvec 395 R)) (Int.add (S17.quick 256 6 8 bias 6 (rvec 395 R)) y2))) (shortcut 256 8 bias 6 6 (Int.add (S18.quick 256 6 8 bias 6 (rvec 395 R)) (Int.add (S19.quick 256 6 8 bias 6 (rvec 395 R)) y4))))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 256 8 bias 395 R 7 P5 y5 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 256 8 bias 395 R 6 S16) (Run.add (Run.quickSource 256 8 bias 395 R 6 S17) ok2))) (Run.quickUp 6 (Run.add (Run.quickSource 256 8 bias 395 R 6 S18) (Run.add (Run.quickSource 256 8 bias 395 R 6 S19) ok4)))).finish eq5
def y6 : Int := seedNext% 256 8 7 P6 R [P5] [y5]
def e6 : Int := (Int.add (S21.quick 256 6 8 bias 7 (rvec 395 R)) (Int.add (S22.quick 256 6 8 bias 7 (rvec 395 R)) y5))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 256 8 bias 395 R 7 P6 y6 :=
  (Run.add (Run.quickSource 256 8 bias 395 R 7 S21) (Run.add (Run.quickSource 256 8 bias 395 R 7 S22) ok5)).finish eq6
def y7 : Int := seedEval% 256 8 8 P7 R
def e7 : Int := (S24.quick 256 6 8 bias 8 (rvec 395 R))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 256 8 bias 395 R 8 P7 y7 :=
  (Run.quickSource 256 8 bias 395 R 8 S24).finish eq7
def y8 : Int := seedNext% 256 8 8 P8 R [P7,P1,P6] [y7,y1,y6]
def e8 : Int := (Int.add (S26.quick 256 6 8 bias 8 (rvec 395 R)) (Int.add (Int.add (S27.quick 256 6 8 bias 8 (rvec 395 R)) y7) (Int.add (shortcut 256 8 bias 5 7 (Int.add (S28.quick 256 6 8 bias 7 (rvec 395 R)) y1)) (shortcut 256 8 bias 6 7 y6))))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 256 8 bias 395 R 8 P8 y8 :=
  (Run.add (Run.quickSource 256 8 bias 395 R 8 S26) (Run.add (Run.add (Run.quickSource 256 8 bias 395 R 8 S27) ok7) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 256 8 bias 395 R 7 S28) ok1)) (Run.quickUp 6 ok6)))).finish eq8
#print axioms ok8
end
end D4.Seed.FourG1C5
