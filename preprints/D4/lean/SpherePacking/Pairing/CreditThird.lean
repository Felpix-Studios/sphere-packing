import CreditBox011
import CreditBox012
import CreditBox111
import CreditBox112
import CreditBox122
import CreditBox222
import CreditCenterTab
import CreditLineTab
import CreditSymmetry

/-! The six nonempty sorted panels use the exact matching price.
The four empty panels follow from the Gram determinant. -/
noncomputable section
namespace D4.Pin.Charge
open Panel D4.Credit.Triple.Charge

theorem signed_third_of
    (hp : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false)
    (hm : Kernel.SpinLiteral.Match.mix = Kernel.expand Kernel.SpinMatch.raw false true)
    (hs : Kernel.SpinLiteral.Match.self = Kernel.expand Kernel.SpinMatch.raw true true) :
    Third profile face := by
  have h : smoothTab.Represents Polynomial.plain :=
    smooth_valid (l:=edgeCost) (center_valid hp) (mixed_valid hm) (line_valid hp hm hs)
  apply Polynomial.third
  intro i j k ij jk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd ij (by decide) | exact absurd jk (by decide) | skip
  · exact excluded00 _ _
  · exact excluded00 _ _
  · exact excluded00 _ _
  · exact panel011 h
  · exact panel012 h
  · exact excluded022 _
  · exact panel111 h
  · exact panel112 h
  · exact panel122 h
  · exact panel222 h

#print axioms signed_third_of
end D4.Pin.Charge
