import LineFrame

/-! # Bound the eight remaining rows as an operator

The nine coordinates from the line proof control the ordinary second
moment of all rows. Subtract the four rows of the chosen frame.
Paper: rounding twelve lines to three cliques, `pair:lines`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

lemma Lines.second (h : Lines L v m a d) (x : E) :
    (∑ i ∈ L, ⟪v i,x⟫^2) ≤ 3.25*‖x‖^2 := by
  have h1 : (∑ k, rowSum L v k * lift x k) = 4 * (∑ i ∈ L, ⟪v i,x⟫^2) - 12*‖x‖^2 := by
    simp only [rowSum,sum_mul]
    rw [sum_comm]
    have he (i) (hi : i ∈ L) : (∑ k, lift (v i) k * lift x k) = 4*⟪v i,x⟫^2 - ‖x‖^2 := by
      rw [lift_formula,h.unit i hi,one_pow,one_mul]
    rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,sum_const,h.card]
    norm_num
  have h2 : (∑ k, lift x k ^ 2) = 3 * (‖x‖^2)^2 := by
    simp only [sq, lift_formula,real_inner_self_eq_norm_sq]
    ring
  have hh := sum_mul_sq_le_sq_mul_sq univ (rowSum L v) (lift x)
  rw [h1,h2,h.rows_total] at hh
  have hs : 3*Y L v ≤ 1 := by linarith [h.funds,h.H_nonneg,T_nonneg L v]
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (‖x‖^2))
  have hx : 4 * (∑ i ∈ L, ⟪v i,x⟫^2) - 12*‖x‖^2 ≤ ‖x‖^2 := by
    refine le_of_sq_le_sq ?_ (sq_nonneg _)
    linarith only [hh,hm]
  linarith

lemma inner_sq_le (x y : E) : ⟪x,y⟫^2 ≤ ‖x‖^2 * ‖y‖^2 := by
  rw [← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

lemma first_four (B : D → E) (hB : error univ B std < 0.0112) (x : E) :
    0.75*‖x‖^2 ≤ ∑ j, ⟪B j,x⟫^2 := by
  have hs (i : D) : (x i)^2 ≤
      1.25 * ⟪B i,x⟫^2 + 5 * (‖B i-std i‖^2 * ‖x‖^2) := by
    have h1 := inner_sq_le (B i-std i) x
    rw [inner_sub_left,inner_std] at h1
    nlinarith [sq_nonneg (5 * ⟪B i,x⟫ - 4 * x i)]
  have hb := sum_le_sum (s := univ) fun i _ => hs i
  rw [← EuclideanSpace.real_norm_sq_eq,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul] at hb
  unfold error at hB
  linarith only [hb,mul_le_mul_of_nonneg_right hB.le (sq_nonneg ‖x‖),sq_nonneg ‖x‖]

variable {p : ι} {e : D ≃ (block L v p)} {F : Frame}

lemma GoodFrame.remaining (hf : GoodFrame L v p e F) (h : Lines L v m a d) (x : E) :
    (∑ i ∈ L \ block L v p, ⟪F (v i),x⟫^2) ≤ 2.5*‖x‖^2 := by
  have he (i : ι) : ⟪v i,F.symm x⟫ = ⟪F (v i),x⟫ := by
    rw [← F.inner_map_map (v i) (F.symm x),F.apply_symm_apply]
  have hu := h.second (F.symm x)
  simp only [he,F.symm.norm_map] at hu
  have hl := first_four _ hf.small x
  have ht : (∑ j, ⟪(F ∘ rows e v) j,x⟫^2) = ∑ i ∈ block L v p, ⟪F (v i),x⟫^2 :=
    sum_enum e (fun i => ⟪F (v i),x⟫^2)
  rw [ht] at hl
  rw [← sum_sdiff (block_sub (v := v) hf.pivot)] at hu
  linarith

lemma GoodFrame.projection_cost (hf : GoodFrame L v p e F) (h : Lines L v m a d) :
    (∑ i ∈ L \ block L v p, ∑ j : D, ((F (v i)) j - ⟪v i,rows e v j⟫)^2) ≤ 0.028 := by
  let x := fun j => (F ∘ rows e v) j - std j
  have he (i : ι) (j : D) : ((F (v i)) j - ⟪v i,rows e v j⟫)^2 = ⟪F (v i),x j⟫^2 := by
    simp only [x,Function.comp_apply,inner_sub_right,F.inner_map_map,std_inner]
    ring
  simp_rw [he]
  rw [sum_comm]
  have hb := sum_le_sum (s := univ) fun j _ => hf.remaining h (x j)
  rw [← mul_sum] at hb
  have hu : (∑ j, ‖x j‖^2) < 0.0112 := hf.small
  linarith

#print axioms GoodFrame.projection_cost
end D4.Pin
