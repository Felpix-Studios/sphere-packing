import RadialConditional
import SpinBankMass

/-! Radial bid on [-1,3/4] with both closed panels including t = 1/2. -/
namespace D4.Radial

theorem pair : offer.Pair :=
  pair_of_expansion Kernel.SpinMass.poly_eq

#print axioms pair
end D4.Radial
