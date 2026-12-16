import CountPureMatchU
import CountRows
import WordSquaresPureU

namespace D4.Credit.Triple.PureU
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Formula.Data

open Squares.PureU
theorem positive : blocks.Good := ⟨t0_nonneg,t1_nonneg,t2_nonneg,t3_nonneg,t4_nonneg⟩
#print axioms positive

theorem finish
    (spin : Kernel.SpinLiteral.U.pair = Kernel.expand Kernel.SpinU.raw false false)
    :
    D4.Tuple.upper.Third (Formula.face faceU) 0.0000000000008370 := by
  have L : lineTab.Represents (Tab.piece D4.Tuple.upper) := lineValid spin
  refine Pure.third (u:=837) (v:=1000000000000000) (c:=503) (d:=1000)
    (by decide) (by decide) (by decide) ?_ ?_ L faceValid positive gapEq bernEq panelValid
  · change (0.503:ℝ) = ((503:ℕ):ℝ)/((1000:ℕ):ℝ)
    norm_num
  · norm_num

#print axioms finish

end D4.Credit.Triple.PureU
