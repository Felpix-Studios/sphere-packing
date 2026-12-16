import CountPureMatchII
import CountRows
import WordSquaresPureII

namespace D4.Credit.Triple.PureII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Formula.Data

open Squares.PureII
theorem positive : blocks.Good := ⟨t0_nonneg,t1_nonneg,t2_nonneg,t3_nonneg,t4_nonneg⟩
#print axioms positive

theorem finish
    (spin : Kernel.SpinLiteral.II.pair = Kernel.expand Kernel.SpinII.raw false false)
    :
    D4.Tuple.second.profile.Third (Formula.face faceII) EdgeII.e₃ := by
  have L : lineTab.Represents (Tab.piece D4.Tuple.second.profile) := lineValid spin
  refine Pure.third (u:=35952933) (v:=20000000000000) (c:=257423) (d:=500000)
    (by decide) (by decide) (by decide) ?_ ?_ L faceValid positive gapEq bernEq panelValid
  · change (0.514846:ℝ) = ((257423:ℕ):ℝ)/((500000:ℕ):ℝ)
    norm_num
  · norm_num [EdgeII.e₃]

#print axioms finish

end D4.Credit.Triple.PureII
