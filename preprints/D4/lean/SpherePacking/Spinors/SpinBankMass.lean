import SpinFold
import CountPackedMass

/-! Checked polynomial cache for the Mass bank. -/
namespace D4.Kernel.SpinMass
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def poly := SpinLiteral.Mass.pair

theorem poly_eq : poly = expand raw false false := by
  rw [poly, expand, if_pos rfl]

#print axioms poly_eq
end D4.Kernel.SpinMass
