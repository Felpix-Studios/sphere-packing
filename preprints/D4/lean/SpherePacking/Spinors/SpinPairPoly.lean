import SpinSparse

/-!
# Sparse arithmetic with one signed generator

A pair (u,v) represents u + J v, with J=ieg. Only the middle coefficient
of the determinant factor contains J. An independent evaluation at the
negative sign cancels the second component exactly.
-/

namespace D4.Spin.Sparse

abbrev Pair := Poly × Poly

noncomputable section
variable (x : Coord) (z : ℂ)

def val (x : Coord) (z : ℂ) (p : Pair) : ℂ := eval x z p.1 + x.J * eval x z p.2

end
end D4.Spin.Sparse
