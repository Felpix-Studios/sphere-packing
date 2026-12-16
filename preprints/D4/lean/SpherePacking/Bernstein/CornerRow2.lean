import CornerInequality
import CornerFace
import CornerBox2
import CornerSOSRow2
import CornerPiece110
import CornerPiece101
import CornerPiece011

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.CornerRow2 Row2
def sums2 : Pure.Dyadic := ⟨s0,s1,s2,s3,s4⟩

theorem sums2_good : sums2.Good := ⟨s0_nonneg,s1_nonneg,s2_nonneg,s3_nonneg,s4_nonneg⟩

theorem gap2_checked :
    Q.same 864 (gap true false row110 row101 row011 faceTab sums2 864) (slack.xyz 864) = true :=
  by decide +kernel

theorem bound2_of (spin : PairOK) : Bound true false :=
  bound (row110_valid spin) (row101_valid spin) (row011_valid spin)
    faceValid sums2_good gap2_checked slack_nonneg

#print axioms sums2_good
#print axioms gap2_checked
#print axioms bound2_of

end D4.Formula.Corners
