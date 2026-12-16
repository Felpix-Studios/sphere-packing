import D4Attainment
import PeriodicRigidity

/-!
# Both densities of every isometric copy of the scaled lattice

The two parity grids give the estimates without any cell or count input.
Each of these packings is periodic even with a single representative.
Paper: attainment, `window:attainment`.
-/

noncomputable section
namespace D4.Rigidity

open MeasureTheory Filter Metric Real
open D4.Window4 (count centreRatio upperCentres Periodic IsPeriod ballVolume growthLimit)
open scoped Topology

variable {P : Set E}

theorem IsD4.periodic (h : IsD4 P) : Periodic P := by
  classical
  obtain ⟨p,hp,F,rfl⟩ := h
  refine ⟨{p},?_⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨p,by simp,?_⟩
  rw [add_sub_cancel_left]
  intro x
  constructor
  · rintro ⟨w,hw,e⟩
    refine ⟨w-v,scaled_sub hw hv,?_⟩
    dsimp only at e ⊢
    rw [map_sub,← add_sub_assoc,e,add_sub_cancel_right]
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w+v,scaled_add hw hv,by dsimp only; rw [map_add,add_assoc]⟩

theorem IsD4.centre_bounds (h : IsD4 P) (y : E) {t : ℝ} (ht : 2 < t) :
    1 / 8 * (1 + (-2)/t)^4 ≤ centreRatio P y t ∧
    centreRatio P y t ≤ 1 / 8 * (1 + 2/t)^4 := by
  have hp : 0 < t := by linarith
  obtain ⟨lo,hi⟩ := h.count_bounds y t
  rw [ballVolume y (sub_pos.mpr ht).le] at lo
  rw [ballVolume y (by positivity : 0 ≤ t+2)] at hi
  rw [centreRatio,ballVolume _ hp.le]
  have pos : 0 < π^2/2 * t^4 := by positivity
  constructor
  · apply (le_div_iff₀ pos).mpr
    calc
      _ = π^2/2 * (t-2)^4 / 8 := by field_simp; ring
      _ ≤ _ := by linarith only [lo]
  · apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ π^2/2 * (t+2)^4 / 8 := by linarith only [hi]
      _ = _ := by field_simp

theorem IsD4.centre_limit (h : IsD4 P) {ι : Type*} {f : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r f atTop) (y : ι → E) :
    Tendsto (fun i => centreRatio P (y i) (r i)) f (𝓝 (1 / 8)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (growthLimit hr _ (-2)) (growthLimit hr _ 2)
  · exact (hr.eventually (eventually_gt_atTop 2)).mono fun i hi => (h.centre_bounds (y i) hi).1
  · exact (hr.eventually (eventually_gt_atTop 2)).mono fun i hi => (h.centre_bounds (y i) hi).2

theorem IsD4.centre_density (h : IsD4 P) : upperCentres P = 1/8 := by
  have lim : Tendsto (fun t : ℝ => ⨆ y : E, centreRatio P y t) atTop (𝓝 (1 / 8)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h.centre_limit (r := fun t : ℝ => t) tendsto_id (fun _ => 0))
      (growthLimit (r := fun t : ℝ => t) tendsto_id _ 2)
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
      exact le_ciSup (f := fun y => centreRatio P y t)
        ⟨_,Set.forall_mem_range.mpr fun y => (h.centre_bounds y ht).2⟩ 0
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
      exact ciSup_le fun y => (h.centre_bounds y ht).2
  exact lim.limsup_eq

#print axioms IsD4.periodic
#print axioms IsD4.centre_bounds
#print axioms IsD4.centre_limit
#print axioms IsD4.centre_density
end D4.Rigidity
