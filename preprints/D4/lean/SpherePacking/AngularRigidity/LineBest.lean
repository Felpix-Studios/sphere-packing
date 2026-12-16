import LinePolar

/-! # Sharpen the polar estimate using the quadratic error
Paper: orthogonal alignment, `pair:polar`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

def coords (B : D → E) (i j : D) := B i j

lemma coords_sq (B : D → E) : sqnorm univ (coords B) = ∑ i, ‖B i‖^2 := by
  unfold sqnorm double
  exact sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq _).symm

lemma quadratic_rem (B : D → E) :
    fro univ (fun i j => -⟪B i,B j⟫) ≤ ∑ i, ‖B i‖^2 := by
  rw [← sq_le_sq₀ (fro_nonneg ..) (sum_nonneg fun _ _ => sq_nonneg _),fro_sq,sq,
    sum_mul]
  unfold sqnorm double
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  rw [neg_sq,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

variable {B : D → E}

lemma best.shift_eq (h : best univ B std) (i j : D) :
    gramDiff B i j + -⟪shift B i,shift B j⟫ = 2 * coords (shift B) i j := by
  rw [h.linear,real_inner_comm (shift B i),show shift B j = B j - std j from rfl,inner_sub_right,std_inner]
  unfold coords
  ring

lemma best.sharp (h : best univ B std) (hG : sqnorm univ (gramDiff B) < 0.04) :
    error univ B std < 0.0112 := by
  let A := coords (shift B)
  let Q := fun i j => -⟪shift B i,shift B j⟫
  let f := fro univ A
  have h1 : f^2 = error univ B std := (fro_sq ..).trans (coords_sq (shift B))
  have h2 : fro univ Q ≤ f^2 := by rw [h1]; exact quadratic_rem _
  have h3 : f ≤ 0.2 := by nlinarith [h.rough]
  have h4 : fro univ (gramDiff B) < 0.2 := by nlinarith [fro_sq univ (gramDiff B)]
  have h5 : fro univ (fun i j => gramDiff B i j + Q i j) = 2*f := by
    rw [← sq_eq_sq₀ (fro_nonneg ..) (mul_nonneg (by norm_num) (fro_nonneg ..)),
      mul_pow,fro_sq]
    unfold A Q
    rw [fro_sq]
    simp only [sqnorm,double,h.shift_eq,mul_pow,← mul_sum]
  have h6 := fro_add univ (gramDiff B) Q
  rw [h5] at h6
  have h7 : f ≤ 0.1058 := by nlinarith
  nlinarith [show 0 ≤ f from fro_nonneg ..]

theorem polar (B : D → E) (hG : sqnorm univ (gramDiff B) < 0.04) :
    ∃ F : Frame, error univ (F ∘ B) std < 0.0112 := by
  obtain ⟨F,_,hF⟩ := best_exists univ B std
  have h : gramDiff (F ∘ B) = gramDiff B := by
    funext i j
    simp only [gramDiff,Function.comp_apply,F.inner_map_map]
  exact ⟨F,hF.sharp (by rw [h]; exact hG)⟩

#print axioms polar
end D4.Pin
