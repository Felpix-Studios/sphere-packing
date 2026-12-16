import PinTangent

/-!
# The covering inequality for the actual scaled D4 shell

Rotate the scaled lattice to the common parity lattice. Its eight axes
and sixteen sign vectors give the needed inequality directly.
Paper: the tangent inequality, `pair:tangent`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

lemma common_hull {x : E} (hx : ‖x‖ = 1) :
    ∃ y : E, short y ∧ Real.sqrt 2 ≤ ⟪x,y⟫ := by
  by_cases h : ∃ i, Real.sqrt 2 ≤ 2*|x i|
  · obtain ⟨i,hi⟩ := h
    have hy : ⟪x, axis i⟫ = 2 * x i := by simp [PiLp.inner_apply]
    rcases le_total 0 (x i) with hp | hn
    · exact ⟨axis i,short_axis i,by rwa [hy, ← abs_of_nonneg hp]⟩
    · rw [abs_of_nonpos hn] at hi
      exact ⟨-axis i,short_neg (short_axis i),by rw [inner_neg_right,hy]; linarith⟩
  push Not at h
  let y : E := WithLp.toLp 2 (fun i => if x i < 0 then -1 else 1)
  have hc : common y := by
    refine ⟨fun i => if x i < 0 then -1 else 0,1,?_⟩
    intro i
    by_cases hi : x i < 0 <;> norm_num [hi,y]
  have hn : ‖y‖ = 2 := by
    apply norm_two
    intro i
    by_cases hi : x i < 0 <;> norm_num [hi,y]
  have he : ⟪x,y⟫ = ∑ i, |x i| := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x i < 0
    · simp [y,hi,abs_of_neg hi]
    · simp [y,hi,abs_of_nonneg (le_of_not_gt hi)]
  have hv : 2 * (∑ i, (x i)^2) ≤ Real.sqrt 2 * (∑ i, |x i|) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hl := mul_le_mul_of_nonneg_right (h i).le (abs_nonneg (x i))
    nlinarith [sq_abs (x i)]
  rw [← EuclideanSpace.real_norm_sq_eq,hx] at hv
  refine ⟨y,⟨hc,hn⟩,?_⟩
  rw [he]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  linarith [sqrt2_sq]

lemma scaled_hull {x : E} (hx : ‖x‖ = 1) :
    ∃ y ∈ scaledD4, ‖y‖ = 2 ∧ R ≤ 2 * ⟪x,y⟫ := by
  obtain ⟨z,hz,he⟩ := common_hull (x := pair x) (by rw [pair.norm_map,hx])
  have hR : R = 2 * Real.sqrt 2 := by nlinarith [radLow,radSquare,sqrt2_sq,Real.sqrt_nonneg 2]
  refine ⟨pair z,common_scaled hz.1,by rw [pair.norm_map,hz.2],?_⟩
  rw [hR, ← pair.inner_map_map x (pair z),pair_pair]
  linarith

variable {ι : Type*} {P S Q : Finset ι} {u v : ι → E} {b : ι → ℝ}

/-- A labelled complete shell, scaled to unit vectors. -/
structure Reference (P : Finset ι) (v : ι → E) : Prop where
  unit : ∀ i ∈ P, ‖v i‖ = 1
  shell : ∀ z : E, ‖z‖ = 2 → ((∃ i ∈ P, (2:ℝ) • v i = z) ↔ z ∈ scaledD4)

lemma Reference.cover (h : Reference P v) {x : E} (hx : ‖x‖ = 1) :
    ∃ i ∈ P, R ≤ 4 * ⟪x,v i⟫ := by
  obtain ⟨z,hz,hn,he⟩ := scaled_hull hx
  obtain ⟨i,hi,hv⟩ := (h.shell z hn).mpr hz
  rw [← hv,real_inner_smul_right] at he
  exact ⟨i,hi,by linarith⟩

lemma Reference.close_cover (h : Reference P v) {x : E} (hx : ‖x‖ = 1)
    {s : ℝ} (hs : 0 ≤ s) (he : error P u v ≤ 100*s^2) :
    ∃ i ∈ P, R ≤ 4 * ⟪x,u i⟫ + 40*s := by
  obtain ⟨i,hi,hv⟩ := h.cover hx
  have hd : ‖u i - v i‖ ^ 2 ≤ error P u v := single_le_sum
    (fun j _ => sq_nonneg ‖u j - v j‖) hi
  have hl : ‖u i - v i‖ ≤ 10*s := by nlinarith [norm_nonneg (u i - v i)]
  have hh := abs_real_inner_le_norm x (u i - v i)
  rw [hx,one_mul,inner_sub_right] at hh
  exact ⟨i,hi,by linarith [le_trans (neg_le_abs _) hh]⟩

variable [DecidableEq ι]

theorem exterior_inward (h : Split S P Q (dots u) b)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hv : Reference P v)
    (he : error P u v ≤ 100*(sigma P b)^2) :
    ∀ j ∈ Q, b j ≤ 52 * sigma P b := by
  intro j hj
  have hj' := h.outer j hj
  obtain ⟨i,hi,hcov⟩ := hv.close_cover (hu j hj') h.sigmaPos he
  have hi' := h.inner i hi
  have hji : j ≠ i := by rintro rfl; exact disjoint_left.mp h.dis hi hj
  have hc := h.sep j hj' i hi' hji
  unfold dots at hc
  have hl : (R-2) * b j ≤ 41 * sigma P b := by
    have hd : rad (b j) = R - (R-2)*b j := rfl
    linarith only [hcov,hc,hd,h.oneRadius i hi,
      capPair (h.radBounds j hj').1 (h.radBounds i hi').1]
  nlinarith [mul_nonneg (show 0 ≤ R-2.8 by linarith [radLow]) (h.pos j hj').le,h.sigmaPos]

#print axioms common_hull
#print axioms scaled_hull
#print axioms exterior_inward

end D4.Pin
