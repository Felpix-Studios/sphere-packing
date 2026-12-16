import WordMixLeftSignII
import WordMixRightSignII
import WordMixDoubleSignII
import CountRows

namespace D4.Credit.Triple.MixII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
open Spin.Sparse (table14)

theorem left
    (hm : Kernel.SpinLiteral.II.mix = Kernel.expand Kernel.SpinII.raw false true)
    (hs : Kernel.SpinLiteral.II.self = Kernel.expand Kernel.SpinII.raw true true) :
    D4.Tuple.second.u.signA D4.Tuple.second.bank table14 D4.Tuple.second.v (D4.Tuple.second.η + D4.Tuple.second.eA) := by
  intro x y z tri
  have h := model_valid hm hs
  exact ⟨model.mult.value x y z, model.mult.value x z y, h.mult x y z, h.mult x z y,
    sub_nonneg.mp (Left.passed (h.left 1024 x y z) tri),
    sub_nonneg.mp (Right.passed (h.right 1344 x y z) tri)⟩

theorem right
    (hm : Kernel.SpinLiteral.II.mix = Kernel.expand Kernel.SpinII.raw false true)
    (hs : Kernel.SpinLiteral.II.self = Kernel.expand Kernel.SpinII.raw true true) :
    D4.Tuple.second.u.signB D4.Tuple.second.bank table14 (D4.Tuple.second.ζ + D4.Tuple.second.eB) := by
  intro x y z tri
  exact sub_nonneg.mp (Double.passed ((model_valid hm hs).pair 1024 x y z) tri)

#print axioms left
#print axioms right

end D4.Credit.Triple.MixII
