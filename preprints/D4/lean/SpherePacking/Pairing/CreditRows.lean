import CreditExpressions
import CreditData
import CreditSpin
import SpinPayload

/-!
# Matching charge from two pointwise signs

The two signs are universal scalar inequalities. Both use the same
rounded pair blocks. Every PSD and tuple incidence condition is checked
before passing to the physical contact count.
-/
noncomputable section
namespace D4.Pin.Charge
open Finset D4.Tuple Spin.Sparse D4.Rigidity
open scoped RealInnerProductSpace
set_option maxHeartbeats 800000

def face (x y z : ℝ) :=
  alpha/3200 * (max 0 (x-1/2) + max 0 (y-1/2) + max 0 (z-1/2))

def profile : Profile where
  L := Kernel.SpinMatch.bank
  T := table14
  c := upper
  H := Block.transverse Block.single pivotBank upper upper false false
  G := harmonic
  pay := toll
  valid := Kernel.SpinMatch.checked
  pass := pass14
  symm := fun _ _ _ => Block.transverse_symm _ _ _ _ _ _ _ _ _

structure Checks : Prop where
  third : Third profile face
  fourth : Fourth profile.L profile.T upper face fee4

variable {ι : Type*} [DecidableEq ι] {P S : Finset ι} {t : ι → ι → ℝ} {u : ι → E}

omit [DecidableEq ι] in
lemma harmonic_good (phys : Physical.Realized P t) :
    Zonal.PSD P (fun i j => harmonic (t i j)) := by
  refine Zonal.PSD.sum (f := fun k i j =>
    ((harmonicRoot k : ℝ)/1000000000000000)^2 * Short.zonal (k+1) (t i j)) ?_
  intro k _
  obtain ⟨v,e,rfl⟩ := phys
  have g := Physical.free_product e (Zonal.PSD.square P (fun _ => 1)) (k+1)
  simp only [one_mul,mul_one] at g
  exact g.scale (sq_nonneg _)

variable [Nonempty ι]

def grams (t : ι → ι → ℝ) : Forms.Grams ι where
  K := Kernel.canonical profile.L profile.T t
  H i j k := profile.H (t i j) (t i k) (t j k)
  G i j := harmonic (t i j)

theorem good (phys : Physical.Realized P t) : Valid P (grams t) where
  pair := Kernel.canonical_mixed profile.valid profile.pass (by simpa using phys :
    Physical.Realized (P ∪ P) t)
  pivot i hi := Block.transversePSD phys hi (erase_subset i P) pivot_valid
    (fun _ => upper) (fun _ => false)
  free := harmonic_good phys

theorem Checks.row (h : Checks) (hu : ∀ i ∈ P, ‖u i‖ = 1) (hp : P.card = 24)
    (cap : between P (dots u) upper) :
    Rows P u (augmented (grams (dots u)) (price toll (dots u)) (faces face (dots u))) := by
  have ph : Physical.Realized P (dots u) := ⟨u,hu,rfl⟩
  have hg : Uses profile P (dots u) (grams (dots u)) := ⟨rfl,by intros; rfl,by intros; rfl⟩
  exact ⟨(good ph).positive hp _ _,augmentedSigns hg ph cap h.third h.fourth,
    fun _ _ _ _ ne => price_eq _ ph ne⟩

theorem Checks.small (h : Checks) (hu : ∀ i ∈ S, ‖u i‖ = 1) :
    Short.SmallPairing S (dots u) (regular S u) :=
  from_rows hu fun P hs hp hc => ⟨_,h.row (fun i hi => hu i (hs hi)) hp hc⟩

open scoped Classical in
theorem Checks.physical (h : Checks) (s : Finset E) (o : E) :
    Short.SmallPairing (Physical.support s o) (Physical.cosine o)
      (Physical.regularDirections scaledD4 s o) :=
  h.small (Physical.all_unit s o)

#print axioms harmonic_good
#print axioms Checks.physical
end D4.Pin.Charge
