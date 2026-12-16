import FourCreditG1C0Rows
import CountSeedNext
import FourCreditShortProof
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.FourG1C0
noncomputable section
open D4.Pin.Charge.Quartet.G1
def y0 : Int := seedEval% 256 8 7 P0 R
def e0 : Int := (S1.quick 256 6 8 bias 7 (rvec 103 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 8 bias 103 R 7 P0 y0 :=
  (Run.quickSource 256 8 bias 103 R 7 S1).finish eq0
def y1 : Int := seedEval% 256 8 6 P1 R
def e1 : Int := (S3.quick 256 6 8 bias 6 (rvec 103 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 256 8 bias 103 R 6 P1 y1 :=
  (Run.quickSource 256 8 bias 103 R 6 S3).finish eq1
def y2 : Int := seedNext% 256 8 7 P2 R [P1] [y1]
def e2 : Int := (shortcut 256 8 bias 5 6 (Int.add (S5.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add (S6.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add (S7.quick 256 6 8 bias 6 (rvec 103 R)) y1))))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 256 8 bias 103 R 7 P2 y2 :=
  (Run.quickUp 5 (Run.add (Run.quickSource 256 8 bias 103 R 6 S5) (Run.add (Run.quickSource 256 8 bias 103 R 6 S6) (Run.add (Run.quickSource 256 8 bias 103 R 6 S7) ok1)))).finish eq2
def y3 : Int := seedNext% 256 8 7 P3 R [P2] [y2]
def e3 : Int := (Int.add (S9.quick 256 6 8 bias 7 (rvec 103 R)) (Int.add (S10.quick 256 6 8 bias 7 (rvec 103 R)) (Int.add (S11.quick 256 6 8 bias 7 (rvec 103 R)) y2)))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 256 8 bias 103 R 7 P3 y3 :=
  (Run.add (Run.quickSource 256 8 bias 103 R 7 S9) (Run.add (Run.quickSource 256 8 bias 103 R 7 S10) (Run.add (Run.quickSource 256 8 bias 103 R 7 S11) ok2))).finish eq3
def y4 : Int := seedEval% 256 8 6 P4 R
def e4 : Int := (S13.quick 256 6 8 bias 6 (rvec 103 R))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 256 8 bias 103 R 6 P4 y4 :=
  (Run.quickSource 256 8 bias 103 R 6 S13).finish eq4
def y5 : Int := seedEval% 256 8 5 P5 R
def e5 : Int := (S15.quick 256 6 8 bias 5 (rvec 103 R))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 256 8 bias 103 R 5 P5 y5 :=
  (Run.quickSource 256 8 bias 103 R 5 S15).finish eq5
def y6 : Int := seedEval% 256 8 6 P6 R
def e6 : Int := (S17.quick 256 6 8 bias 6 (rvec 103 R))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 256 8 bias 103 R 6 P6 y6 :=
  (Run.quickSource 256 8 bias 103 R 6 S17).finish eq6
def y7 : Int := seedNext% 256 8 6 P7 R [P6,P5] [y6,y5]
def e7 : Int := (Int.add (S19.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add (S20.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add y6 (shortcut 256 8 bias 6 5 (Int.add (S21.quick 256 6 8 bias 5 (rvec 103 R)) (Int.add (S22.quick 256 6 8 bias 5 (rvec 103 R)) y5))))))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 256 8 bias 103 R 6 P7 y7 :=
  (Run.add (Run.quickSource 256 8 bias 103 R 6 S19) (Run.add (Run.quickSource 256 8 bias 103 R 6 S20) (Run.add ok6 (Run.quickUp 6 (Run.add (Run.quickSource 256 8 bias 103 R 5 S21) (Run.add (Run.quickSource 256 8 bias 103 R 5 S22) ok5)))))).finish eq7
def y8 : Int := seedNext% 256 8 7 P8 R [P4,P7] [y4,y7]
def e8 : Int := (Int.add (shortcut 256 8 bias 5 6 (Int.add (S24.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add (S25.quick 256 6 8 bias 6 (rvec 103 R)) (Int.add (S26.quick 256 6 8 bias 6 (rvec 103 R)) y4)))) (shortcut 256 8 bias 6 6 y7))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 256 8 bias 103 R 7 P8 y8 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 256 8 bias 103 R 6 S24) (Run.add (Run.quickSource 256 8 bias 103 R 6 S25) (Run.add (Run.quickSource 256 8 bias 103 R 6 S26) ok4)))) (Run.quickUp 6 ok7)).finish eq8
def y9 : Int := seedNext% 256 8 7 P9 R [P8] [y8]
def e9 : Int := (Int.add (S28.quick 256 6 8 bias 7 (rvec 103 R)) (Int.add (S29.quick 256 6 8 bias 7 (rvec 103 R)) y8))
theorem eq9 : e9 = y9 := by decide +kernel
theorem ok9 : Run 256 8 bias 103 R 7 P9 y9 :=
  (Run.add (Run.quickSource 256 8 bias 103 R 7 S28) (Run.add (Run.quickSource 256 8 bias 103 R 7 S29) ok8)).finish eq9
def y10 : Int := seedEval% 256 8 8 P10 R
def e10 : Int := (S31.quick 256 6 8 bias 8 (rvec 103 R))
theorem eq10 : e10 = y10 := by decide +kernel
theorem ok10 : Run 256 8 bias 103 R 8 P10 y10 :=
  (Run.quickSource 256 8 bias 103 R 8 S31).finish eq10
def y11 : Int := seedNext% 256 8 8 P11 R [P10,P0,P3,P9] [y10,y0,y3,y9]
def e11 : Int := (Int.add y10 (Int.add (shortcut 256 8 bias 4 7 y0) (Int.add (shortcut 256 8 bias 5 7 y3) (shortcut 256 8 bias 6 7 y9))))
theorem eq11 : e11 = y11 := by decide +kernel
theorem ok11 : Run 256 8 bias 103 R 8 P11 y11 :=
  (Run.add ok10 (Run.add (Run.quickUp 4 ok0) (Run.add (Run.quickUp 5 ok3) (Run.quickUp 6 ok9)))).finish eq11
#print axioms ok11
end
end D4.Seed.FourG1C0
