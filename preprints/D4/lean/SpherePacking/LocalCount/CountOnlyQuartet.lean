import CountPointwise
import CountRadialProof
import CountPassMass
import CountPassII
import CountPassU
import CountMarkedII

/-! Each field of `Quartets` is an inequality `Fourth` on the six cosines
    of four directions. `Quartets.checks` adds the pair, triple and mixed
    estimates. `Quartets.inputs` applies them to a realized star. -/
noncomputable section
namespace D4.Tuple
open Formula Formula.Data
open Spin.Sparse (table14)

structure Quartets : Prop where
  mass : Fourth MassData.massBank table14 (3/4) (face faceMass) Costs.m6
  rowII : Fourth second.bank table14 second.u.c (face faceII) second.e₄
  top : Fourth upper.L table14 upper.c (face faceU) 0.00000000004369

theorem Quartets.checks (q : Quartets) : Checks where
  mass := ⟨Radial.offer,face faceMass,Radial.pair,Corners.triple,q.mass⟩
  rowII := ⟨face faceII,IIPure.purePass,q.rowII,MixedII.left,MixedII.right⟩
  top := ⟨face faceU,Data.U.purePass,q.top⟩

theorem Quartets.inputs {ι : Type*} [DecidableEq ι] {S : Finset ι} {t : ι → ι → ℝ}
    (q : Quartets) (h : Physical.Realized S t) : Short.Inputs S t :=
  q.checks.inputs h

#print axioms Quartets.checks
#print axioms Quartets.inputs
end D4.Tuple
