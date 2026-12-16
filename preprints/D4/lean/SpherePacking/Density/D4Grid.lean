import D4Rigidity
import WindowLower

/-!
# The two parity grids in physical scale

Each grid has spacing two along each axis. Distinct grids are separated
because every coordinate difference is an odd integer. The orthogonal
transformation preserves counts on every corresponding pair of windows.
Paper: attainment, `window:attainment`.
-/

noncomputable section
namespace D4.Rigidity
open MeasureTheory Metric
open D4.Window4 (Packing count finiteSelection)

lemma even_square {m : ℤ} (h : m ≠ 0) : (4 : ℝ) ≤ (2 * (m : ℝ))^2 := by
  have hm : (4 : ℤ) ≤ (2*m)^2 := by
    rcases (show m ≤ -1 ∨ 1 ≤ m by omega) with h|h <;> nlinarith only [h]
  exact_mod_cast hm

lemma odd_square (m : ℤ) : (1 : ℝ) ≤ (2 * (m : ℝ) + 1)^2 := by
  have hm : (1 : ℤ) ≤ (2*m+1)^2 := by
    rcases le_or_gt m 0 with h|h
    · rcases lt_or_eq_of_le h with h|h
      · have h' : m ≤ -1 := by omega
        nlinarith only [h']
      · simp [h]
    · nlinarith only [h]
  exact_mod_cast hm

lemma split_grid (x : E) : common x ↔ x ∈ grid 0 ∨ x ∈ grid 1 := by
  constructor
  · rintro ⟨k,b,hk⟩
    rcases (show b = 2 * (b / 2) ∨ b = 2 * (b / 2) + 1 by omega) with h|h
    · left
      refine ⟨fun i => k i + b / 2, ?_⟩
      intro i
      rw [hk]
      have e : (b:ℝ) = 2 * ((b/2:ℤ):ℝ) := by exact_mod_cast h
      push_cast
      linarith only [e]
    · right
      refine ⟨fun i => k i + b / 2, ?_⟩
      intro i
      rw [hk]
      have e : (b:ℝ) = 2 * ((b/2:ℤ):ℝ) + 1 := by exact_mod_cast h
      push_cast
      linarith only [e]
  · rintro (h|h) <;> exact grid_common h

lemma grids_disjoint : Disjoint (grid 0) (grid 1) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨k,hk⟩ ⟨l,hl⟩
  have h := (hk 0).symm.trans (hl 0)
  norm_num at h
  have h' : 2*k 0 = 2*l 0 + 1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact h
  omega

lemma common_length {x : E} (hx : common x) (hn : x ≠ 0) : 4 ≤ ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rcases (split_grid x).mp hx with ⟨k,hk⟩|⟨k,hk⟩
  · have ex : ∃ i, k i ≠ 0 := by
      by_contra! h
      apply hn
      ext i
      simp [hk,h]
    obtain ⟨i,hi⟩ := ex
    calc
      _ ≤ (x i)^2 := by simpa [hk] using even_square hi
      _ ≤ _ := Finset.single_le_sum (f := fun j => (x j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · calc
      _ = ∑ _i : Fin 4, (1 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun i _ => by simpa [hk] using odd_square (k i)

lemma common_packing : Packing {x | common x} := by
  intro x hx y hy ne
  change 2 ≤ dist x y
  rw [dist_eq_norm]
  have h := common_length (common_sub hx hy) (sub_ne_zero.mpr ne)
  nlinarith only [h,norm_nonneg (x-y)]

lemma grid_packing (b : ℤ) : Packing (grid b) :=
  Set.Pairwise.mono (fun _ h => grid_common h) common_packing

theorem scaled_packing : Packing scaledD4 := by
  intro x hx y hy ne
  have d : 2 ≤ dist (pair x) (pair y) :=
    common_packing (scaled_common hx) (scaled_common hy) (fun h => ne (pair.injective h))
  rwa [pair.isometry.dist_eq] at d

lemma grid_count (u : E) (t : ℝ) :
    count scaledD4 u t = count (grid 0) (pair u) t + count (grid 1) (pair u) t := by
  have eq : pair '' (scaledD4 ∩ closedBall u t) =
      (grid 0 ∩ closedBall (pair u) t) ∪ (grid 1 ∩ closedBall (pair u) t) := by
    rw [← Set.union_inter_distrib_right]
    ext x
    constructor
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      refine ⟨(split_grid _).mp (scaled_common hy), mem_closedBall.mpr ?_⟩
      rw [pair.isometry.dist_eq]
      exact mem_closedBall.mp h
    · rintro ⟨hx,h⟩
      refine ⟨pair x, ⟨common_scaled ((split_grid _).mpr hx), mem_closedBall.mpr ?_⟩,
        pair_pair x⟩
      rw [← pair_pair u, pair.isometry.dist_eq]
      exact mem_closedBall.mp h
  have disj : Disjoint (grid 0 ∩ closedBall (pair u) t) (grid 1 ∩ closedBall (pair u) t) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left grids_disjoint
  unfold count
  rw [← Set.InjOn.ncard_image (f := pair) pair.injective.injOn, eq,
      Set.ncard_union_eq disj (finiteSelection (grid_packing 0) _ _)
        (finiteSelection (grid_packing 1) _ _), Nat.cast_add]

#print axioms D4.Rigidity.scaled_packing
#print axioms D4.Rigidity.grid_count
end D4.Rigidity
