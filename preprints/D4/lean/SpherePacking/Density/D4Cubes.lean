import D4Grid

/-!
# Counting points of √2 D4 by half-open cubes

In each of the two parity grids separately the cubes [xᵢ−1,xᵢ+1) partition
the ambient space. We compare their exact volumes with Euclidean balls.
The two comparisons are then added because the centre sets are disjoint.
Paper: attainment, `window:attainment`.
-/

noncomputable section
namespace D4.Rigidity

open MeasureTheory Metric
open D4.Window4 (count finiteSelection ballVolume)

def slab (x : E) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (x i - 1) (x i + 1))

def cube (x : E) : Set E := WithLp.ofLp ⁻¹' slab x

lemma cube_iff {x y : E} : y ∈ cube x ↔ ∀ i, x i - 1 ≤ y i ∧ y i < x i + 1 := by
  simp [cube,slab,Set.mem_pi]

lemma slab_measurable (x : E) : MeasurableSet (slab x) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma cube_measurable (x : E) : MeasurableSet (cube x) :=
  (PiLp.volume_preserving_ofLp (Fin 4)).measurable (slab_measurable x)

lemma cube_volume (x : E) : volume.real (cube x) = 16 := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 4)).measureReal_preimage
    (slab_measurable x).nullMeasurableSet]
  have h : (fun i => x i - 1) ≤ fun i => x i + 1 := by
    intro i
    dsimp
    linarith
  rw [measureReal_def, slab, Real.volume_pi_Ico_toReal h]
  norm_num [show ∀ i, x i + 1 - (x i - 1) = 2 from fun i => by ring]

lemma cube_dist {x y : E} (hy : y ∈ cube x) : dist y x ≤ 2 := by
  have h : ‖y-x‖^2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 4, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨lo,hi⟩ := cube_iff.mp hy i
        have a : 0 ≤ y i - x i + 1 := by linarith
        have b : 0 ≤ 1 - (y i - x i) := by linarith
        rw [PiLp.sub_apply]
        nlinarith only [mul_nonneg a b]
      _ = _ := by norm_num
  rw [dist_eq_norm]
  nlinarith only [h,norm_nonneg (y-x)]

lemma cube_finite (x : E) : volume (cube x) ≠ ⊤ :=
  measure_ne_top_of_subset
    (show cube x ⊆ closedBall x 2 from fun _ h => mem_closedBall.mpr (cube_dist h))
    measure_closedBall_lt_top.ne

lemma cube_cover (b : ℤ) (y : E) : ∃ x ∈ grid b, y ∈ cube x := by
  let k := fun i => ⌊(y i - (b : ℝ) + 1)/2⌋
  let x : E := WithLp.toLp 2 (fun i => 2*(k i : ℝ) + (b : ℝ))
  refine ⟨x,⟨k,fun _ => rfl⟩,cube_iff.mpr ?_⟩
  intro i
  dsimp [x,k]
  constructor
  · linarith only [Int.floor_le ((y i - (b : ℝ) + 1)/2)]
  · linarith only [Int.lt_floor_add_one ((y i - (b : ℝ) + 1)/2)]

lemma cube_unique {b : ℤ} {x z y : E} (hx : x ∈ grid b) (hz : z ∈ grid b)
    (hy : y ∈ cube x) (hy' : y ∈ cube z) : x = z := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hz
  ext i
  obtain ⟨a,c⟩ := cube_iff.mp hy i
  obtain ⟨d,e⟩ := cube_iff.mp hy' i
  rw [hk,hl]
  have h : k i = l i := by
    have eq1 : k i < l i + 1 := by
      apply Int.cast_lt (R := ℝ) |>.mp
      push_cast
      linarith only [a,e,hk i,hl i]
    have eq2 : l i < k i + 1 := by
      apply Int.cast_lt (R := ℝ) |>.mp
      push_cast
      linarith only [d,c,hk i,hl i]
    omega
  rw [h]

theorem grid_bounds (b : ℤ) (u : E) (r : ℝ) :
    volume.real (closedBall u (r-2)) ≤ 16 * count (grid b) u r ∧
    16 * count (grid b) u r ≤ volume.real (closedBall u (r+2)) := by
  have fin := finiteSelection (grid_packing b) u r
  let s := fin.toFinset
  have se : (s : Set E) = grid b ∩ closedBall u r := fin.coe_toFinset
  have dis : Set.PairwiseDisjoint (s : Set E) cube := by
    rw [se]
    intro x hx z hz ne
    exact Set.disjoint_left.mpr fun _ h h' => ne (cube_unique hx.1 hz.1 h h')
  have total := measureReal_biUnion_finset (μ := volume) dis
    (fun x _ => cube_measurable x) (fun x _ => cube_finite x)
  have low : closedBall u (r-2) ⊆ ⋃ x ∈ s, cube x := by
    intro y hy
    obtain ⟨x,hx,h⟩ := cube_cover b y
    have mem : x ∈ grid b ∩ closedBall u r := by
      refine ⟨hx,mem_closedBall.mpr ?_⟩
      linarith only [dist_triangle x y u, dist_comm x y, mem_closedBall.mp hy, cube_dist h]
    exact Set.mem_iUnion₂.mpr ⟨x, show x ∈ (s : Set E) by rwa [se], h⟩
  have high : (⋃ x ∈ s, cube x) ⊆ closedBall u (r+2) := by
    intro y hy
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hy
    have mem : x ∈ grid b ∩ closedBall u r := se ▸ (show x ∈ (s : Set E) from hx)
    apply mem_closedBall.mpr
    linarith only [dist_triangle y x u, mem_closedBall.mp mem.2, cube_dist h]
  simp only [cube_volume, Finset.sum_const, nsmul_eq_mul] at total
  rw [count, ← se, Set.ncard_coe_finset, mul_comm, ← total]
  exact ⟨measureReal_mono low (measure_ne_top_of_subset high measure_closedBall_lt_top.ne),
    measureReal_mono high measure_closedBall_lt_top.ne⟩

/-- Exact count envelopes with uniform radius cost two. -/
theorem scaled_bounds (u : E) (r : ℝ) :
    volume.real (closedBall u (r-2)) ≤ 8 * count scaledD4 u r ∧
    8 * count scaledD4 u r ≤ volume.real (closedBall u (r+2)) := by
  obtain ⟨a,b⟩ := grid_bounds 0 (pair u) r
  obtain ⟨c,d⟩ := grid_bounds 1 (pair u) r
  rw [grid_count]
  have inv (t : ℝ) : volume.real (closedBall (pair u) t) = volume.real (closedBall u t) := by
    rcases le_or_gt 0 t with h|h
    · rw [ballVolume _ h,ballVolume _ h]
    · simp [closedBall_eq_empty.mpr h]
  rw [inv] at a b c d
  constructor <;> linarith

#print axioms D4.Rigidity.cube_volume
#print axioms D4.Rigidity.grid_bounds
#print axioms D4.Rigidity.scaled_bounds
end D4.Rigidity
