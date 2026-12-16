import PackingTheorem4
import DensityAttained
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Disjoint open balls of any common positive radius

The statement in PackingTheorem4 uses separation two and the largest
covered fraction among translated closed windows. Here the balls and the
windows are open. The upper density may instead be taken at the origin.
A real basis of periods suffices for the periodic equality assertion.
Paper: deleting centers and open balls, `window:attainment`.
-/
noncomputable section
namespace SpherePacking4
open MeasureTheory Metric Filter Real
open scoped Pointwise Classical Topology

def OpenPacking (a : ℝ) (X : Set Space) : Prop :=
  X.PairwiseDisjoint fun x => ball x a

def openFraction (a : ℝ) (X : Set Space) (y : Space) (t : ℝ) : ℝ :=
  volume.real (ball y t ∩ ⋃ x ∈ X, ball x a) / volume.real (ball y t)

def fixedDensity (a : ℝ) (X : Set Space) : ℝ :=
  limsup (openFraction a X 0) atTop

def BasisPeriods (X : Set Space) : Prop :=
  ∃ b : Module.Basis (Fin 4) ℝ Space, ∀ i z, z + b i ∈ X ↔ z ∈ X

variable {a : ℝ} {X : Set Space}

theorem scaled_packing_iff (ha : 0 < a) (X : Set Space) :
    OpenPacking a (a • X) ↔ Packing X := by
  have eq (x y : Space) :
      Disjoint (ball (a • x) a) (ball (a • y) a) ↔ 2 ≤ dist x y := by
    rw [disjoint_ball_ball_iff ha ha, dist_smul₀, Real.norm_eq_abs, abs_of_pos ha,
      show a+a = a*2 by ring, mul_le_mul_iff_right₀ ha]
  constructor
  · intro h x hx y hy n
    exact (eq x y).mp (h (show a • x ∈ a • X from ⟨x,hx,rfl⟩)
      (show a • y ∈ a • X from ⟨y,hy,rfl⟩) ((MulAction.injective₀ ha.ne').ne n))
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ n
    exact (eq x y).mpr (h hx hy (fun he => n (congrArg (a • ·) he)))

theorem normalize_packing (ha : 0 < a) (X : Set Space) :
    OpenPacking a X ↔ Packing (a⁻¹ • X) := by
  rw [← scaled_packing_iff ha, smul_inv_smul₀ ha.ne']

private theorem countable_centres (h : Packing X) : X.Countable := by
  apply (Set.countable_iUnion fun n : ℕ =>
    (D4.Window4.finiteSelection h 0 (n : ℝ)).countable).mono
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  exact Set.mem_iUnion.mpr ⟨n,hx,mem_closedBall.mpr hn.le⟩

private theorem ball_ae (x : Space) (r : ℝ) :
    ball x r =ᵐ[volume] closedBall x r := by
  rw [ae_eq_set, Set.sdiff_eq_empty.mpr ball_subset_closedBall, closedBall_sdiff_ball]
  exact ⟨measure_empty, Measure.addHaar_sphere volume x r⟩

theorem unit_open (h : Packing X) (y : Space) (t : ℝ) :
    openFraction 1 X y t = fraction X y t := by
  have all : (⋃ x ∈ X, ball x 1) =ᵐ[volume] ⋃ x ∈ X, closedBall x 1 :=
    ae_eq_set_biUnion (countable_centres h) (fun x _ => ball_ae x 1)
  exact congrArg₂ (· / ·) (measureReal_congr ((ball_ae y t).inter all))
    (measureReal_congr (ball_ae y t))

private theorem smul_fraction (ha : 0 < a) (X : Set Space) (y : Space) (t : ℝ) :
    openFraction a (a • X) (a • y) (a*t) = openFraction 1 X y t := by
  have balls : a • (⋃ x ∈ X, ball x 1) = ⋃ x ∈ a • X, ball x a := by
    simp only [Set.smul_set_iUnion₂, _root_.smul_ball ha.ne', Real.norm_eq_abs, abs_of_pos ha, mul_one]
    ext z
    simp only [Set.mem_iUnion₂]
    constructor
    · rintro ⟨x,hx,hz⟩
      exact ⟨a • x,⟨x,hx,rfl⟩,hz⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,hx,hz⟩
  have win : a • ball y t = ball (a • y) (a*t) := by
    rw [_root_.smul_ball ha.ne', Real.norm_eq_abs, abs_of_pos ha]
  have vol (s : Set Space) : volume.real (a • s) =
      a ^ Module.finrank ℝ Space * volume.real s := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ha.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [openFraction, ← balls, ← win, ← Set.smul_set_inter₀ ha.ne', vol, vol]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')

theorem normalized_fraction (ha : 0 < a) (h : OpenPacking a X) (y : Space) (t : ℝ) :
    openFraction a X y t = fraction (a⁻¹ • X) (a⁻¹ • y) (t/a) := by
  rw [← unit_open ((normalize_packing ha X).mp h),
    ← smul_fraction ha, smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne',
    mul_div_cancel₀ t ha.ne']

private def periods (X : Set Space) : AddSubgroup Space where
  carrier := {v | ∀ z, z + v ∈ X ↔ z ∈ X}
  zero_mem' := fun z => by rw [add_zero]
  add_mem' := by
    intro u v hu hv z
    rw [← add_assoc]
    exact (hv _).trans (hu z)
  neg_mem' := by
    intro v hv z
    simpa using (hv (z + -v)).symm

/-- Subtract integer multiples of the periods. The remaining point is
in a bounded ball and hence in a finite set of orbit representatives. -/
theorem periodic_of_basis (h : Packing X) (p : BasisPeriods X) : Periodic X := by
  obtain ⟨b,hb⟩ := p
  let R := ∑ i, ‖b i‖
  let f := D4.Window4.finiteSelection h 0 R
  refine ⟨f.toFinset, ?_⟩
  intro x hx
  let k (i : Fin 4) := ⌊b.repr x i⌋
  let v := ∑ i, (k i : ℤ) • b i
  have hv : v ∈ periods X :=
    (periods X).sum_mem (fun i _ => (periods X).zsmul_mem (hb i) _)
  have hxv : x - v ∈ X := (hv (x-v)).mp (by simpa using hx)
  have eq : x - v = ∑ i, (b.repr x i - (k i : ℝ)) • b i := by
    simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, b.sum_repr]
    rfl
  have bound : x - v ∈ closedBall (0 : Space) R := by
    rw [mem_closedBall,dist_zero_right,eq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have lower : 0 ≤ b.repr x i - (k i : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have upper : b.repr x i - (k i : ℝ) ≤ 1 := by
      unfold k
      linarith only [Int.lt_floor_add_one (b.repr x i)]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg lower]
    exact mul_le_of_le_one_left (norm_nonneg _) upper
  refine ⟨x-v, f.mem_toFinset.mpr ⟨hxv,bound⟩, ?_⟩
  rw [sub_sub_cancel]
  exact hv

private theorem scale_basis (ha : a ≠ 0) (p : BasisPeriods X) : BasisPeriods (a • X) := by
  obtain ⟨b,hb⟩ := p
  let g := LinearEquiv.smulOfNeZero ℝ Space a ha
  refine ⟨b.map g, ?_⟩
  intro i z
  change z + a • b i ∈ a • X ↔ z ∈ a • X
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha, Set.mem_smul_set_iff_inv_smul_mem₀ ha,
      smul_add, inv_smul_smul₀ ha]
  exact hb i _

theorem finite_open (sharp : Statement) (ha : 0 < a) (h : OpenPacking a X)
    (y : Space) {t : ℝ} (ht : 0 < t) :
    openFraction a X y t ≤ π^2/16 * (1 + a*(1+√2)/t)^4 := by
  rw [normalized_fraction ha h]
  have bound := (sharp.1 _ ((normalize_packing ha X).mp h)).1 (a⁻¹ • y) _ (div_pos ht ha)
  rwa [div_div_eq_mul_div, mul_comm (1+√2) a] at bound

theorem moving_open (sharp : Statement) (ha : 0 < a) (h : OpenPacking a X)
    {ι : Type*} {f : Filter ι} [NeBot f] {r : ι → ℝ} (hr : Tendsto r f atTop)
    (y : ι → Space) :
    limsup (fun i => openFraction a X (y i) (r i)) f ≤ π^2/16 ∧
    (BasisPeriods X →
     (limsup (fun i => openFraction a X (y i) (r i)) f = π^2/16 ↔ Copy (a⁻¹ • X))) := by
  have hu := (normalize_packing ha X).mp h
  have rr : Tendsto (fun i => r i / a) f atTop := hr.atTop_div_const ha
  have ub := (sharp.1 _ hu).2
  have le := D4.Window4.movingLeUpper (a⁻¹ • X) rr (fun i => a⁻¹ • y i)
  simp only [normalized_fraction ha h]
  refine ⟨le.trans ub.1, fun p => ⟨fun eq => (ub.2.2
    (periodic_of_basis hu (scale_basis (inv_ne_zero ha.ne') p))).1.mp
    (le_antisymm ub.1 (eq.ge.trans le)), fun c => ?_⟩⟩
  have hc : D4.Rigidity.IsD4 (a⁻¹ • X) := c
  exact (hc.limit rr (fun i => a⁻¹ • y i)).limsup_eq

theorem lattice_open (ha : 0 < a) :
    OpenPacking a (a • lattice) ∧ fixedDensity a (a • lattice) = π^2/16 := by
  have h := (scaled_packing_iff ha lattice).mpr D4.Rigidity.scaled_isD4.packing
  refine ⟨h, ?_⟩
  have rr : Tendsto (fun t : ℝ => t / a) atTop atTop := tendsto_id.atTop_div_const ha
  rw [fixedDensity]
  simp only [funext (fun t => normalized_fraction ha h 0 t), inv_smul_smul₀ ha.ne', smul_zero]
  exact (D4.Rigidity.scaled_isD4.limit rr (fun _ => 0)).limsup_eq

theorem fixed_open (sharp : Statement) (ha : 0 < a) (h : OpenPacking a X) :
    fixedDensity a X ≤ π^2/16 ∧
    (BasisPeriods X → (fixedDensity a X = π^2/16 ↔ Copy (a⁻¹ • X))) :=
  moving_open sharp ha h (r := fun t : ℝ => t) tendsto_id (fun _ => 0)

theorem greatest_open (sharp : Statement) (ha : 0 < a) :
    IsGreatest (fixedDensity a '' {X : Set Space | OpenPacking a X}) (π^2/16) := by
  obtain ⟨h,eq⟩ := lattice_open ha
  refine ⟨⟨a • lattice,h,eq⟩, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact (fixed_open sharp ha hX).1

theorem zero_radius (X : Set Space) (y : Space) (t : ℝ) :
    openFraction 0 X y t = 0 := by
  simp [openFraction]

#print axioms scaled_packing_iff
#print axioms normalize_packing
#print axioms unit_open
#print axioms normalized_fraction
#print axioms periodic_of_basis
#print axioms finite_open
#print axioms moving_open
#print axioms lattice_open
#print axioms fixed_open
#print axioms greatest_open
#print axioms zero_radius
end SpherePacking4
