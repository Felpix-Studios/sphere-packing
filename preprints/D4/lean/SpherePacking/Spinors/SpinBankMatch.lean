import SpinFold
import CreditSpin

/-! Checked polynomial cache for the Match bank. -/
namespace D4.Kernel.SpinMatch
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def poly := SpinLiteral.Match.pair

private theorem differentMass : raw ≠ SpinMass.raw :=
  Pack.distinguish (by decide +kernel)

private theorem differentU : raw ≠ SpinU.raw :=
  Pack.distinguish (by decide +kernel)

private theorem differentII : raw ≠ SpinII.raw :=
  Pack.distinguish (by decide +kernel)

def mixPoly := SpinLiteral.Match.mix
def selfPoly := SpinLiteral.Match.self

theorem poly_eq : poly = expand raw false false := by
  rw [poly, expand, if_neg differentMass, if_neg differentU, if_neg differentII, if_pos rfl]

theorem mixPoly_eq : mixPoly = expand raw false true := by
  rw [mixPoly, expand, if_neg differentII, if_pos rfl]

theorem selfPoly_eq : selfPoly = expand raw true true := by
  rw [selfPoly, expand, if_neg differentII, if_pos rfl]

#print axioms poly_eq
#print axioms mixPoly_eq
#print axioms selfPoly_eq
end D4.Kernel.SpinMatch
