import CornerInequality
import CornerFace
import CornerBox3
import CornerSOSRow3
import CornerPiece111

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.CornerRow3 Row3
def sums3 : Pure.Dyadic := ⟨t0,t1,t2,t3,t4⟩

theorem sums3_good : sums3.Good := ⟨t0_nonneg,t1_nonneg,t2_nonneg,t3_nonneg,t4_nonneg⟩

theorem gap3_checked :
    Q.same 864 (gap true true row111 row111 row111 faceTab sums3 864) (slack.xyz 864) = true :=
  by decide +kernel

theorem bound3_of (spin : PairOK) : Bound true true :=
  bound (row111_valid spin) (row111_valid spin) (row111_valid spin)
    faceValid sums3_good gap3_checked slack_nonneg

#print axioms sums3_good
#print axioms gap3_checked
#print axioms bound3_of

end D4.Formula.Corners
