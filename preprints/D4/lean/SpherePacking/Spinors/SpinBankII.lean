import SpinFold
import CountPackedII

/-! Checked polynomial cache for the II bank. -/
namespace D4.Kernel.SpinII
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def poly := SpinLiteral.II.pair

private theorem differentMass : raw ≠ SpinMass.raw :=
  Pack.distinguish (by decide +kernel)

private theorem differentU : raw ≠ SpinU.raw :=
  Pack.distinguish (by decide +kernel)

def mixPoly := SpinLiteral.II.mix
def selfPoly := SpinLiteral.II.self

theorem poly_eq : poly = expand raw false false := by
  rw [poly, expand, if_neg differentMass, if_neg differentU, if_pos rfl]

theorem mixPoly_eq : mixPoly = expand raw false true := by
  rw [mixPoly, expand, if_pos rfl]

theorem selfPoly_eq : selfPoly = expand raw true true := by
  rw [selfPoly, expand, if_pos rfl]

#print axioms poly_eq
#print axioms mixPoly_eq
#print axioms selfPoly_eq
end D4.Kernel.SpinII
