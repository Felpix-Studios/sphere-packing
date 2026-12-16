import LinePairs

/-! # The midpoint and direction coordinates of the twelve lines
Paper: rounding twelve lines to three cliques, `pair:lines`. -/

noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} {P L S Q : Finset ι} {u v m : ι → E} {a d b : ι → ℝ}
    {f : ι → ι}

structure Lines (L : Finset ι) (v m : ι → E) (a d : ι → ℝ) : Prop where
  card : L.card = 12
  unit : ∀ i ∈ L, ‖v i‖ = 1
  pos : ∀ i ∈ L, 0 < a i
  balance : ∀ i ∈ L, (a i)^2 + ‖m i‖^2 = 1
  mid : (∑ i ∈ L, ‖m i‖^2) < 0.005
  radial : ∀ i ∈ L, 0 ≤ d i
  budget : (∑ i ∈ L, d i) < 0.0001
  cap : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
    a i * a j * |⟪v i,v j⟫| ≤ 1/2 - ⟪m i,m j⟫ + (d i+d j)/8

def Endpoints (L : Finset ι) (f : ι → ι) (u v m : ι → E) (a : ι → ℝ) :=
  ∀ i ∈ L, u i = m i + a i • v i ∧ u (f i) = m i - a i • v i

lemma endpoints {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hc : 0 < credit ⟪x,y⟫) :
    ∃ (v m : E) (a : ℝ), ‖v‖ = 1 ∧ 0 < a ∧ a^2 + ‖m‖^2 = 1 ∧
      ‖m‖^2 = (1+⟪x,y⟫)/2 ∧ x = m + a • v ∧ y = m - a • v := by
  let m := (1/2:ℝ) • (x+y)
  let w := (1/2:ℝ) • (x-y)
  have hm : ‖m‖^2 = (1+⟪x,y⟫)/2 := by
    rw [show m = _ from rfl,norm_smul,mul_pow,norm_add_sq_real,hx,hy,Real.norm_eq_abs]
    norm_num
    ring
  have hw : ‖w‖^2 = (1-⟪x,y⟫)/2 := by
    rw [show w = _ from rfl,norm_smul,mul_pow,norm_sub_sq_real,hx,hy,Real.norm_eq_abs]
    norm_num
    ring
  have hp : 0 < ‖w‖ := by nlinarith [credit_pos.mp hc,norm_nonneg w]
  refine ⟨‖w‖⁻¹ • w,m,‖w‖,?_,hp,by linarith,hm,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [smul_inv_smul₀ hp.ne']
    change x = (1/2:ℝ) • (x+y) + (1/2:ℝ) • (x-y)
    rw [← smul_add,add_add_sub_cancel,← two_smul ℝ,smul_smul]
    norm_num
  · rw [smul_inv_smul₀ hp.ne']
    change y = (1/2:ℝ) • (x+y) - (1/2:ℝ) • (x-y)
    rw [← smul_sub,add_sub_sub_cancel,← two_smul ℝ,smul_smul]
    norm_num

lemma paired_cap {x y p q : E} {r s t w α β : ℝ}
    (h1 : 4 * ⟪x + α • p, y + β • q⟫ ≤ r+t-2)
    (h2 : 4 * ⟪x - α • p, y - β • q⟫ ≤ s+w-2)
    (h3 : 4 * ⟪x + α • p, y - β • q⟫ ≤ r+w-2)
    (h4 : 4 * ⟪x - α • p, y + β • q⟫ ≤ s+t-2) :
    α * β * |⟪p,q⟫| ≤ 1/2 - ⟪x,y⟫ + ((r-2+(s-2))+(t-2+(w-2)))/8 := by
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at h1 h2 h3 h4
  rcases le_total 0 ⟪p,q⟫ with h | h
  · rw [abs_of_nonneg h]
    linarith only [h1,h2]
  rw [abs_of_nonpos h]
  linarith only [h3,h4]

variable [DecidableEq ι]

lemma Pairs.left (h : Pairs P L f u) (i : ι) (hi : i ∈ L) : i ∈ P := by
  rw [← h.cover]; exact mem_union_left _ hi

lemma Pairs.right (h : Pairs P L f u) (i : ι) (hi : i ∈ L) : f i ∈ P := by
  rw [← h.cover]; exact mem_union_right _ (mem_image_of_mem _ hi)

lemma Pairs.opposite (h : Pairs P L f u) {i j : ι} (hi : i ∈ L) (hj : j ∈ L) : i ≠ f j :=
  fun e => disjoint_left.mp h.dis (e ▸ hi) (mem_image_of_mem _ hj)

lemma Pairs.group (h : Pairs P L f u) (g : ι → ℝ) :
    (∑ i ∈ P, g i) = ∑ i ∈ L, (g i + g (f i)) := by
  rw [← h.cover,sum_union h.dis,sum_image h.inj,sum_add_distrib]

lemma Pairs.lines (h : Pairs P L f u) (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hs : Split S P Q (dots u) b) (hl : sigma P b < 0.0001) :
    ∃ v m a d, Lines L v m a d ∧ Endpoints L f u v m a := by
  have hex i (hi : i ∈ L) := endpoints (hu i (h.left i hi)) (hu _ (h.right i hi)) (h.pos i hi)
  choose! v m a hv hp hb hm he he' using hex
  let d (i : ι) := (rad (b i)-2) + (rad (b (f i))-2)
  refine ⟨v,m,a,d,⟨h.card,hv,hp,hb,?_,?_,?_,?_⟩,fun i hi => ⟨he i hi,he' i hi⟩⟩
  · exact (sum_congr rfl hm).trans_lt h.cost
  · exact fun i hi => add_nonneg (hs.radialCost _ (h.left i hi)) (hs.radialCost _ (h.right i hi))
  · unfold sigma at hl
    rw [h.group] at hl
    exact hl
  intro i hi j hj ne
  have hcap (k) (hk : k ∈ P) (l) (hl : l ∈ P) (hne : k ≠ l) :
      4 * ⟪u k,u l⟫ ≤ rad (b k) + rad (b l) - 2 := by
    have hk' := hs.inner k hk
    have hl' := hs.inner l hl
    have hc := hs.sep k hk' l hl' hne
    unfold dots at hc
    linarith only [hc,capPair (hs.radBounds k hk').1 (hs.radBounds l hl').1]
  have h1 := hcap _ (h.left i hi) _ (h.left j hj) ne
  have h2 := hcap _ (h.right i hi) _ (h.right j hj) (fun eq => ne (h.inj hi hj eq))
  have h3 := hcap _ (h.left i hi) _ (h.right j hj) (h.opposite hi hj)
  have h4 := hcap _ (h.right i hi) _ (h.left j hj) (h.opposite hj hi).symm
  rw [he i hi,he j hj] at h1
  rw [he' i hi,he' j hj] at h2
  rw [he i hi,he' j hj] at h3
  rw [he' i hi,he j hj] at h4
  exact paired_cap h1 h2 h3 h4

#print axioms Pairs.lines
end D4.Pin
