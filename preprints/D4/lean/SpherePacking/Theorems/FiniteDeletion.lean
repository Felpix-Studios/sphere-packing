import DensityAttained
import PackingTheorem4

/-!
# Finite deletions and equality

Removing a finite set of lattice sites costs a uniformly bounded volume
and number of centres in every window. Thus the limiting ratios still
equal the lattice ratios. A finite nonempty set of holes has no nonzero
period, so the equality classification needs its periodicity assumption.
This proof uses only the lattice estimates.
Paper: deleting centers and open balls, `window:attainment`.
-/
noncomputable section
namespace D4.Rigidity
open MeasureTheory Metric Filter Real
open D4.Window4 (Packing region count covered fraction centreRatio upperDensity
  upperCentres finiteSelection IsPeriod Periodic ballVolume growthLimit)
open scoped Topology Classical
variable {P : Set E}

private theorem removed_counts (h : Packing P) (s : Finset E) (y : E) (t : ℝ) :
    count P y t - s.card ≤ count (P \ ↑s) y t ∧
    count (P \ ↑s) y t ≤ count P y t := by
  have e : (P \ (s : Set E)) ∩ closedBall y t = (P ∩ closedBall y t) \ (s : Set E) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have lo := Set.ncard_le_ncard_sdiff_add_ncard (P ∩ closedBall y t) (s : Set E) s.finite_toSet
  rw [Set.ncard_coe_finset] at lo
  have hi := Set.ncard_le_ncard
    (show (P ∩ closedBall y t) \ (s : Set E) ⊆ P ∩ closedBall y t from Set.sdiff_subset)
    (finiteSelection h y t)
  unfold count
  rw [e, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

private theorem removed_volume (s : Finset E) (y : E) (t : ℝ) :
    covered P y t - (s.card : ℝ) * (π^2/2) ≤ covered (P \ ↑s) y t ∧
    covered (P \ ↑s) y t ≤ covered P y t := by
  let w (X : Set E) := closedBall y t ∩ region X 1
  have fin (X : Set E) : volume (w X) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_closedBall_lt_top.ne
  have sub : w (P \ ↑s) ⊆ w P := by
    rintro z ⟨b,hz⟩
    obtain ⟨x,hx,d⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨b,Set.mem_iUnion₂.mpr ⟨x,hx.1,d⟩⟩
  have split : w P ⊆ w (P \ ↑s) ∪ w (s : Set E) := by
    rintro z ⟨b,hz⟩
    obtain ⟨x,hx,d⟩ := Set.mem_iUnion₂.mp hz
    by_cases a : x ∈ s
    · exact Or.inr ⟨b,Set.mem_iUnion₂.mpr ⟨x,a,d⟩⟩
    · exact Or.inl ⟨b,Set.mem_iUnion₂.mpr ⟨x,⟨hx,a⟩,d⟩⟩
  have uni : volume (w (P \ ↑s) ∪ w (s : Set E)) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      measure_closedBall_lt_top.ne
  have u := measureReal_biUnion_finset_le (μ := volume) s (fun x => closedBall x 1)
  change volume.real (region (s : Set E) 1) ≤ _ at u
  simp only [ballVolume _ zero_le_one,one_pow,mul_one,Finset.sum_const,nsmul_eq_mul] at u
  have loss : volume.real (w (s : Set E)) ≤ (s.card : ℝ) * (π^2/2) := by
    have bounded : volume (region (s : Set E) 1) ≠ ⊤ :=
      measure_biUnion_ne_top s.finite_toSet (fun _ _ => measure_closedBall_lt_top.ne)
    exact (measureReal_mono Set.inter_subset_right bounded).trans u
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono split uni).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl loss))),measureReal_mono sub (fin P)⟩

private theorem ball_grows :
    Tendsto (fun t : ℝ => π^2/2 * t^4) atTop atTop :=
  tendsto_const_mul_pow_atTop (by decide) (by positivity)

private theorem limit_delete {q : E → ℝ → ℝ} {a b d k : ℝ}
    (bounds : ∀ y t, 3 < t →
      d * (1 + a/t)^4 - k / (π^2/2 * t^4) ≤ q y t ∧ q y t ≤ d * (1 + b/t)^4) :
    limsup (fun t : ℝ => ⨆ y : E, q y t) atTop = d ∧
    ∀ f : ℝ → E, Tendsto (fun t : ℝ => q (f t) t) atTop (𝓝 d) := by
  have lo : Tendsto (fun t : ℝ => d * (1 + a/t)^4 - k / (π^2/2 * t^4)) atTop (𝓝 d) := by
    simpa only [sub_zero] using (growthLimit (r := fun t : ℝ => t) tendsto_id d a).sub
      (ball_grows.const_div_atTop k)
  have hi := growthLimit (r := fun t : ℝ => t) tendsto_id d b
  constructor
  · apply Tendsto.limsup_eq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_gt_atTop (3 : ℝ)] with t ht
      have bounded : BddAbove (Set.range (fun y => q y t)) :=
        ⟨_,Set.forall_mem_range.mpr fun y => (bounds y t ht).2⟩
      exact (bounds 0 t ht).1.trans (le_ciSup bounded 0)
    · filter_upwards [eventually_gt_atTop (3 : ℝ)] with t ht
      exact ciSup_le fun y => (bounds y t ht).2
  · intro f
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_gt_atTop (3 : ℝ)] with t ht using (bounds (f t) t ht).1
    · filter_upwards [eventually_gt_atTop (3 : ℝ)] with t ht using (bounds (f t) t ht).2

/-- Every finite deletion preserves both densities, even for moving windows. -/
theorem IsD4.delete_finite (h : IsD4 P) (s : Finset E) :
    Packing (P \ ↑s) ∧ upperDensity (P \ ↑s) = π^2 / 16 ∧
    upperCentres (P \ ↑s) = 1/8 ∧
    ∀ y : ℝ → E,
      Tendsto (fun t : ℝ => fraction (P \ ↑s) (y t) t) atTop (𝓝 (π^2/16)) ∧
      Tendsto (fun t : ℝ => centreRatio (P \ ↑s) (y t) t) atTop (𝓝 (1/8)) := by
  have vol := limit_delete (q := fraction (P \ ↑s)) (d := π^2 / 16)
      (a := -3) (b := 3) (k := (s.card : ℝ) * (π^2/2)) (by
    intro y t ht
    have pos : 0 < t := by linarith
    obtain ⟨l,r⟩ := removed_volume (P := P) s y t
    have e := ballVolume y pos.le
    constructor
    · rw [← e]
      refine (sub_le_sub_right (h.fraction_lower y ht) _).trans ?_
      rw [fraction,fraction,← sub_div]
      exact div_le_div_of_nonneg_right l measureReal_nonneg
    · exact (div_le_div_of_nonneg_right r measureReal_nonneg).trans (h.fraction_upper y pos))
  have num := limit_delete (q := centreRatio (P \ ↑s)) (d := 1/8)
      (a := -2) (b := 2) (k := s.card) (by
    intro y t ht
    have pos : 0 < t := by linarith
    obtain ⟨l,r⟩ := removed_counts h.packing s y t
    obtain ⟨p,q⟩ := h.centre_bounds y (show 2 < t by linarith)
    constructor
    · rw [← ballVolume y pos.le]
      refine (sub_le_sub_right p _).trans ?_
      rw [centreRatio,centreRatio,← sub_div]
      exact div_le_div_of_nonneg_right l measureReal_nonneg
    · exact (div_le_div_of_nonneg_right r measureReal_nonneg).trans q)
  exact ⟨Set.Pairwise.mono Set.sdiff_subset h.packing,vol.1,num.1,
    fun y => ⟨vol.2 y,num.2 y⟩⟩

private theorem IsD4.period_between (h : IsD4 P) {x y : E}
    (hx : x ∈ P) (hy : y ∈ P) : IsPeriod P (x-y) := by
  obtain ⟨p,_,U,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  dsimp only
  rw [add_sub_add_left_eq_sub,← map_sub]
  have hv := scaled_sub ha hb
  intro z
  constructor
  · rintro ⟨u,hu,e⟩
    refine ⟨u-(a-b),scaled_sub hu hv,?_⟩
    dsimp only at e ⊢
    rw [map_sub,← add_sub_assoc,e,add_sub_cancel_right]
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+(a-b),scaled_add hu hv,by dsimp only; rw [map_add,add_assoc]⟩

private theorem IsD4.infinite (h : IsD4 P) : P.Infinite := by
  intro fin
  obtain ⟨t,hgt,ht⟩ := ((ball_grows.eventually (eventually_gt_atTop (8 * (P.ncard : ℝ)))).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have cov := h.cover 0 t
  rw [ballVolume _ ht.le] at cov
  have bound : count P 0 (t+2) ≤ P.ncard := by
    unfold count
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left fin
  exact hgt.not_ge (cov.trans (by gcongr))

/-- A nonempty finite set of missing sites forces every period to vanish. -/
theorem IsD4.delete_aperiodic (h : IsD4 P) (s : Finset E) (hs : (s : Set E) ⊆ P)
    (ne : s.Nonempty) : ¬ Periodic (P \ ↑s) := by
  rintro ⟨reps,hreps⟩
  have sub : P ⊆ (s : Set E) ∪ (reps : Set E) := by
    intro x hx
    by_cases hit : x ∈ s
    · exact Or.inl hit
    have mem : x ∈ P \ (s : Set E) := ⟨hx,hit⟩
    obtain ⟨a,ha,per⟩ := hreps x mem
    let v := x-a
    have anchor : a ∈ P \ (s : Set E) := (per a).mp (by rw [show a + (x-a) = x by abel]; exact mem)
    have all : IsPeriod P v := h.period_between hx anchor.1
    have missing {z : E} (hz : z ∈ P) (no : z ∉ P \ (s : Set E)) : z ∈ s :=
      Classical.byContradiction fun hnot => no ⟨hz,hnot⟩
    have zero : v = 0 := by
      ext i
      obtain ⟨z,hz,mx⟩ := s.exists_max_image (fun w => w i) ne
      have plus : z + v ∈ s := missing ((all z).mpr (hs hz))
        (fun m => ((per z).mp m).2 hz)
      have minus : z - v ∈ s := missing ((all (z-v)).mp (by rw [sub_add_cancel]; exact hs hz))
        (fun m => (show z ∈ P \ (s : Set E) from by
          simpa only [sub_add_cancel] using (show z-v+v ∈ P \ (s : Set E) from (per _).mpr m)).2 hz)
      have u := mx _ plus
      have l := mx _ minus
      change z i + v i ≤ z i at u
      change z i - v i ≤ z i at l
      change v i = (0 : ℝ)
      linarith
    have eq : x = a := sub_eq_zero.mp zero
    exact Or.inr (by rw [eq]; exact ha)
  exact h.infinite ((s.finite_toSet.union reps.finite_toSet).subset sub)

#print axioms IsD4.delete_finite
#print axioms IsD4.delete_aperiodic
end D4.Rigidity

namespace SpherePacking4
open Real

theorem one_hole :
    Packing (lattice \ {0}) ∧ density (lattice \ {0}) = π^2 / 16 ∧
    centreDensity (lattice \ {0}) = 1/8 ∧ ¬ Periodic (lattice \ {0}) ∧ ¬ Copy (lattice \ {0}) := by
  have h := D4.Rigidity.scaled_isD4
  have positive := h.delete_finite {0}
  have neg := h.delete_aperiodic {0} (by
    simpa using D4.Rigidity.scaled_zero) (by simp)
  rw [Finset.coe_singleton] at positive neg
  exact ⟨positive.1,positive.2.1,positive.2.2.1,neg,fun copy =>
    neg (D4.Rigidity.IsD4.periodic copy)⟩

theorem empty_deletion : Periodic (lattice \ (∅ : Set Space)) := by
  rw [Set.sdiff_empty]
  exact D4.Rigidity.scaled_isD4.periodic

#print axioms one_hole
#print axioms empty_deletion
end SpherePacking4
