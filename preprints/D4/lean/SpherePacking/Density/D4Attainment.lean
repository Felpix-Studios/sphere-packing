import D4Cubes

/-!
# Exact attained density

The estimates apply to any translated and orthogonally transformed copy.
The volume argument uses no general packing bound or cell inequalities.
Paper: attainment, `window:attainment`.
-/

noncomputable section
namespace D4.Rigidity

open MeasureTheory Metric Filter Real
open D4.Window4 (Packing count covered fraction upperDensity upperCentres centreRatio
  ballVolume lowerBound ratio growthLimit fractionNonneg coveredBound limsupSup lowerOfCount)

def IsD4 (P : Set E) : Prop :=
  ∃ p ∈ P, ∃ F : Frame, P = (fun v => p + F v) '' scaledD4

lemma scaled_zero : (0 : E) ∈ scaledD4 := by
  rw [← common_pair_iff, map_zero]
  exact common_zero

lemma scaled_add {x y : E} (hx : x ∈ scaledD4) (hy : y ∈ scaledD4) :
    x + y ∈ scaledD4 := by
  rw [← common_pair_iff, map_add]
  exact common_add (scaled_common hx) (scaled_common hy)

lemma scaled_sub {x y : E} (hx : x ∈ scaledD4) (hy : y ∈ scaledD4) :
    x - y ∈ scaledD4 := by
  rw [← common_pair_iff, map_sub]
  exact common_sub (scaled_common hx) (scaled_common hy)

lemma scaled_isD4 : IsD4 scaledD4 := by
  refine ⟨0,scaled_zero,LinearIsometryEquiv.refl ℝ E,?_⟩
  simp

variable {P : Set E}

lemma IsD4.packing (h : IsD4 P) : Packing P := by
  obtain ⟨p,_,F,rfl⟩ := h
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hne
  change 2 ≤ dist (p + F u) (p + F v)
  rw [dist_add_left, F.isometry.dist_eq]
  exact scaled_packing hu hv (fun eq => hne (by rw [eq]))

lemma translated_count (p : E) (F : Frame) (u : E) (t : ℝ) :
    count ((fun v => p + F v) '' scaledD4) (p + F u) t = count scaledD4 u t := by
  let f := fun v => p + F v
  have inj : Function.Injective f := fun _ _ eq => F.injective (add_left_cancel eq)
  have eq : f '' scaledD4 ∩ closedBall (p+F u) t = f '' (scaledD4 ∩ closedBall u t) := by
    ext z
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,d⟩
      refine ⟨v,⟨hv,?_⟩,rfl⟩
      simpa only [mem_closedBall,f,dist_add_left,F.isometry.dist_eq] using d
    · rintro ⟨v,⟨hv,d⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa only [mem_closedBall,f,dist_add_left,F.isometry.dist_eq] using d⟩
  change ((f '' scaledD4 ∩ closedBall (p + F u) t).ncard : ℝ) = _
  rw [eq, Set.InjOn.ncard_image inj.injOn]
  rfl

theorem IsD4.count_bounds (h : IsD4 P) (u : E) (t : ℝ) :
    volume.real (closedBall u (t-2)) ≤ 8 * count P u t ∧
    8 * count P u t ≤ volume.real (closedBall u (t+2)) := by
  obtain ⟨p,_,F,rfl⟩ := h
  let y := F.symm (u-p)
  have eq : u = p + F y := by simp [y]
  have inv (r : ℝ) : volume.real (closedBall u r) = volume.real (closedBall y r) := by
    rcases le_or_gt 0 r with hr|hr
    · rw [ballVolume _ hr,ballVolume _ hr]
    · simp [closedBall_eq_empty.mpr hr]
  rw [inv, inv, eq, translated_count]
  exact scaled_bounds y t

lemma IsD4.cover (h : IsD4 P) (u : E) (t : ℝ) :
    volume.real (closedBall u t) ≤ 8 * count P u (t+2) := by
  simpa using (h.count_bounds u (t+2)).1

theorem IsD4.fraction_upper (h : IsD4 P) (u : E) {t : ℝ} (ht : 0 < t) :
    fraction P u t ≤ π^2 / 16 * (1 + 3/t)^4 := by
  have upper := (h.count_bounds u (t+1)).2
  rw [ballVolume _ (by positivity : 0 ≤ t+1+2), show t+1+2 = t+3 by ring] at upper
  rw [fraction,ballVolume u ht.le, ← @D4.Window.sharp (π^2 / 2) π rfl]
  exact ratio ht (by positivity) (coveredBound h.packing u t) upper

theorem IsD4.fraction_lower (h : IsD4 P) (u : E) {t : ℝ} (ht : 3 < t) :
    π^2 / 16 * (1 + (-3)/t)^4 ≤ fraction P u t := by
  have pos : 0 < t := by linarith
  have lower := (h.count_bounds u (t-1)).1
  rw [show t-1-2 = t-3 by ring,ballVolume _ (sub_pos.mpr ht).le] at lower
  have small := lowerBound h.packing u (t-1)
  rw [sub_add_cancel] at small
  rw [fraction,ballVolume u pos.le]
  apply (le_div_iff₀ (by positivity : 0 < π^2 / 2 * t^4)).mpr
  calc
    _ = π^2 / 16 * (π^2 / 2 * (t-3)^4) := by field_simp; ring
    _ ≤ _ := by
      linarith only [small,mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ π^2 / 16)]

/-- Actual covered fractions converge even when the window moves. -/
theorem IsD4.limit (h : IsD4 P) {ι : Type*} {f : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r f atTop) (u : ι → E) :
    Tendsto (fun i => fraction P (u i) (r i)) f (nhds (π^2 / 16)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (growthLimit hr _ (-3)) (growthLimit hr _ 3)
  · exact (hr.eventually (eventually_gt_atTop 3)).mono fun i hi => h.fraction_lower (u i) hi
  · exact (hr.eventually (eventually_gt_atTop 0)).mono fun i hi => h.fraction_upper (u i) hi

/-- The limsup over radii of the supremum over translates is attained exactly. -/
theorem IsD4.density (h : IsD4 P) : upperDensity P = π^2 / 16 :=
  le_antisymm (limsupSup (d := 3) (fractionNonneg P) fun u _ ht => h.fraction_upper u ht)
    (lowerOfCount h.packing (B := 2) (by norm_num) (fun t _ => h.cover 0 t))

#print axioms D4.Rigidity.IsD4.limit
#print axioms D4.Rigidity.IsD4.density
end D4.Rigidity
