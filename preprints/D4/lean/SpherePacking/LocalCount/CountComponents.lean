import CountFormula
import SpinFold
import CountPureSigns

/-! Exact polynomial components of the pure and mixed expressions. -/
namespace D4.Formula
open Six Frac Kernel.Fold
open Spin.Sparse (table14)

def kfour (p : Poly) : Frac := ⟨k4 p,denom false false,denom_pos _ _⟩
noncomputable section
variable (x y z u v w : ℝ) {L : List Packed.Spin} {p : Poly}

theorem kfour_eq (h : p = Kernel.expand L false false) :
    atR x y z u v w (kfour p) = Kernel.four (L.map Packed.Spin.part) table14 x y z u v w :=
  k4_eq h x y z u v w

#print axioms kfour_eq
end
end D4.Formula
