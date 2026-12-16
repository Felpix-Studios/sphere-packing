import WordMixFinishII
import SpinBankII

namespace D4.Formula.MixedII
open Spin.Sparse (table14)

theorem left : D4.Tuple.second.u.signA D4.Tuple.second.bank table14 D4.Tuple.second.v (D4.Tuple.second.η + D4.Tuple.second.eA) :=
  Credit.Triple.MixII.left Kernel.SpinII.mixPoly_eq Kernel.SpinII.selfPoly_eq

theorem right : D4.Tuple.second.u.signB D4.Tuple.second.bank table14 (D4.Tuple.second.ζ + D4.Tuple.second.eB) :=
  Credit.Triple.MixII.right Kernel.SpinII.mixPoly_eq Kernel.SpinII.selfPoly_eq

#print axioms left
#print axioms right
end D4.Formula.MixedII
