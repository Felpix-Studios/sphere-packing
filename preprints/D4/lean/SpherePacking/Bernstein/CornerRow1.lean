import CornerInequality
import CornerFace
import CornerBox1
import CornerSOSRow1
import CornerPiece001
import CornerPiece010
import CornerPiece100

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.CornerRow1 Row1
def sums1 : Pure.Dyadic := ⟨s0,s1,s2,s3,s4⟩

theorem sums1_good : sums1.Good := ⟨s0_nonneg,s1_nonneg,s2_nonneg,s3_nonneg,s4_nonneg⟩

theorem gap1_checked :
    Q.same 864 (gap false true row001 row010 row100 faceTab sums1 864) (slack.xyz 864) = true :=
  by decide +kernel

theorem bound1_of (spin : PairOK) : Bound false true :=
  bound (row001_valid spin) (row010_valid spin) (row100_valid spin)
    faceValid sums1_good gap1_checked slack_nonneg

#print axioms sums1_good
#print axioms gap1_checked
#print axioms bound1_of

end D4.Formula.Corners
