import SpinFold
import CountPackedU

/-! Checked polynomial cache for the U bank. -/
namespace D4.Kernel.SpinU
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def poly := SpinLiteral.U.pair

private theorem differentMass : raw ≠ SpinMass.raw :=
  Pack.distinguish (by decide +kernel)

theorem poly_eq : poly = expand raw false false := by
  rw [poly, expand, if_neg differentMass, if_pos rfl]

#print axioms poly_eq
end D4.Kernel.SpinU
