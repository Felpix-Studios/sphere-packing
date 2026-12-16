import CreditPanels
import CreditRows

/-! Keep the pointwise price and cancellation independently of
the packed polynomial realization. -/
noncomputable section
namespace D4.Pin.Charge.Polynomial
open Kernel.SpinMatch
open Spin.Sparse (table14)
variable (x y z : ℝ)
set_option maxHeartbeats 1400000

def edgeValue (x : ℝ) : ℝ :=
  Kernel.diag bank table14 x + q/23 +
    Block.transverse Block.single pivotBank upper upper false false x x 1 +
    harmonic x + harmonic 1/23 + extraTwo profile x

def plain (x y z : ℝ) :=
  22*(profile.center x y z + profile.center z x y + profile.center y z x) +
  edgeValue x + edgeValue y + edgeValue z + 22*extraThree profile x y z

lemma face_mean : Tuple.mean face x y z = face x y z := by
  unfold Tuple.mean face
  ring

theorem cancellation :
    signed profile face x y z =
      plain x y z - Panel.penalty x - Panel.penalty y - Panel.penalty z := by
  rw [signed,Tuple.Profile.expr,face_mean,plain]
  have edge (t : ℝ) :
      profile.line t + extraTwo profile t = edgeValue t - Panel.penalty t -
        (231*alpha/1600)*max 0 (t-1/2) := by
    change Kernel.diag bank table14 t + toll t +
      Block.transverse Block.single pivotBank upper upper false false t t 1 +
      harmonic t + harmonic 1/23 + extraTwo profile t = _
    unfold toll rate edgeValue Panel.penalty
    ring
  unfold face
  linear_combination edge x + edge y + edge z

#print axioms cancellation
end D4.Pin.Charge.Polynomial
