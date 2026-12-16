import RadialDiagonal
import RadialSides

/-! Both closed angular pieces are checked here. Their sole mathematical
input is the identity of the mass pair with its spin expansion. -/
namespace D4.Radial

theorem pair_of_expansion
    (spin : Kernel.SpinLiteral.Mass.pair = Kernel.expand Kernel.SpinMass.raw false false) :
    offer.Pair :=
  Cube.pair (Cube.diagonal spin)

#print axioms pair_of_expansion
end D4.Radial
