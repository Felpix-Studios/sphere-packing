import LineFrame

/-! # Error of the half-sign rounding across the chosen four lines
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L J : Finset ι} {v m : ι → E} {a d : ι → ℝ}

def half (x : ℝ) : ℝ := if x < 0 then -1/2 else 1/2

lemma half_error (x : ℝ) (hx : 1 - 4*x^2 ≤ 1/2) :
    11.56 * (x - half x)^2 ≤ (1 - 4*x^2)^2 := by
  have hp : 0.35 ≤ |x| := by nlinarith [abs_nonneg x,sq_abs x]
  have h1 : (x - half x)^2 = (|x| - 1/2)^2 := by
    rw [half]
    split
    · rename_i hn; rw [abs_of_neg hn]; ring
    · rename_i hn; rw [abs_of_nonneg (le_of_not_gt hn)]
  have h2 : 11.56 ≤ (2+4*|x|)^2 := by nlinarith
  rw [h1,mul_comm]
  apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq
  rw [← mul_pow]
  have he : (|x|-1/2)*(2+4*|x|) = -(1-4*x^2) := by nlinarith [sq_abs x]
  rw [he,neg_sq]

lemma cross_bound (hs : J ⊆ L) :
    2 * (∑ i ∈ L \ J, ∑ j ∈ J, W v i j ^ 2) ≤ sqnorm L (W v) := by
  have h1 : (∑ i ∈ L \ J, ∑ j ∈ J, W v i j ^ 2) ≤ ∑ i ∈ L \ J, ∑ j ∈ L, W v i j ^ 2 :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have h2 : (∑ i ∈ L \ J, ∑ j ∈ J, W v i j ^ 2) ≤ ∑ i ∈ J, ∑ j ∈ L, W v i j ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset : L \ J ⊆ L) (fun _ _ _ => sq_nonneg _))
    exact sum_congr rfl fun j _ => by rw [W_symm v j i]
  rw [two_mul,sqnorm,double,← sum_sdiff hs]
  exact add_le_add h1 h2

lemma Lines.between_error (h : Lines L v m a d) {p : ι} (hp : p ∈ L)
    {i j : ι} (hi : i ∈ L \ block L v p) (hj : j ∈ block L v p) :
    11.56 * (⟪v i,v j⟫ - half ⟪v i,v j⟫)^2 ≤ W v i j ^ 2 := by
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  have he : ¬ 1/2 < entry v i j := by
    intro he
    apply hi'
    rw [h.clique hp hj]
    exact (in_block hi).mpr (Or.inr (by rw [entry_symm]; exact he))
  have hn : i ≠ j := fun e => hi' (e ▸ hj)
  rw [W,edge,adj,if_neg he,sub_zero,entry,if_neg hn]
  rw [entry,if_neg hn] at he
  exact half_error _ (le_of_not_gt he)

lemma Lines.sign_cost (h : Lines L v m a d) {p : ι} (hp : p ∈ L) (e : D ≃ (block L v p)) :
    (∑ i ∈ L \ block L v p, ∑ j, (⟪v i,rows e v j⟫ - half ⟪v i,rows e v j⟫)^2) < 0.0105 := by
  have he := sum_le_sum (s := L \ block L v p) fun i hi =>
    sum_le_sum (s := block L v p) fun _ hj => h.between_error hp hi hj
  simp only [← mul_sum] at he
  have hW := h.round_total
  rw [fro_sq] at hW
  have hx (i : ι) : (∑ j, (⟪v i,rows e v j⟫ - half ⟪v i,rows e v j⟫)^2) =
      ∑ j ∈ block L v p, (⟪v i,v j⟫ - half ⟪v i,v j⟫)^2 :=
    sum_enum e (fun j => (⟪v i,v j⟫ - half ⟪v i,v j⟫)^2)
  simp_rw [hx]
  linarith only [he,hW,h.funds,h.H_nonneg,h.Y_nonneg,
    cross_bound (v := v) (block_sub (v := v) hp)]

#print axioms Lines.sign_cost
end D4.Pin
