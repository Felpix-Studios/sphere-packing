import CornerInequality
import CornerFace
import CornerBox0
import CornerSOSRow0
import CornerPiece000

noncomputable section
namespace D4.Formula.Corners
open Credit.Triple
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.CornerRow0 Row0
def sums0 : Pure.Dyadic := ⟨t0,t1,t2,t3,t4⟩

theorem sums0_good : sums0.Good := ⟨t0_nonneg,t1_nonneg,t2_nonneg,t3_nonneg,t4_nonneg⟩

theorem gap0_checked :
    Q.same 864 (gap false false row000 row000 row000 faceTab sums0 864) (slack.xyz 864) = true :=
  by decide +kernel

theorem bound0_of (spin : PairOK) : Bound false false :=
  bound (row000_valid spin) (row000_valid spin) (row000_valid spin)
    faceValid sums0_good gap0_checked slack_nonneg

#print axioms sums0_good
#print axioms gap0_checked
#print axioms bound0_of

end D4.Formula.Corners
