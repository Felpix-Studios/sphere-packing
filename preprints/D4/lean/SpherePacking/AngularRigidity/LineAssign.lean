import LineCross
import LineOperator

/-! # Rounding all twelve lines in the chosen frame
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

def halfVector (B : D → E) (x : E) : E := WithLp.toLp 2 fun i => half ⟪x,B i⟫

lemma half_short (B : D → E) (x : E) : short ((2:ℝ) • halfVector B x) := by
  constructor
  · refine ⟨fun i => if ⟪x,B i⟫ < 0 then -1 else 0,1,?_⟩
    intro i
    by_cases h : ⟪x,B i⟫ < 0 <;> norm_num [halfVector,half,h]
  apply norm_two
  intro i
  by_cases h : ⟪x,B i⟫ < 0 <;> norm_num [halfVector,half,h]

lemma std_short (i : D) : short ((2:ℝ) • std i) := by
  convert short_axis i using 1
  ext j
  simp

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}
    {p : ι} {e : D ≃ (block L v p)} {F : Frame}

def roundLine (e : D ≃ (block L v p)) (i : ι) : E :=
  if h : i ∈ block L v p then std (e.symm ⟨i,h⟩) else halfVector (rows e v) (v i)

lemma round_short (e : D ≃ (block L v p)) (i : ι) : short ((2:ℝ) • roundLine e i) := by
  unfold roundLine
  split
  · exact std_short _
  exact half_short .. 

lemma GoodFrame.inside (hf : GoodFrame L v p e F) :
    (∑ i ∈ block L v p, ‖F (v i) - roundLine e i‖^2) < 0.0112 := by
  rw [← sum_enum e]
  apply lt_of_eq_of_lt _ hf.small
  refine sum_congr rfl fun j _ => ?_
  simp [roundLine,(e j).property,rows]

lemma GoodFrame.outside (hf : GoodFrame L v p e F) (h : Lines L v m a d) :
    (∑ i ∈ L \ block L v p, ‖F (v i) - roundLine e i‖^2) ≤ 0.073 := by
  let f (i : ι) (j : D) := (F (v i)) j - ⟪v i,rows e v j⟫
  let g (i : ι) (j : D) := ⟪v i,rows e v j⟫ - half ⟪v i,rows e v j⟫
  have he (i) (hi : i ∈ L \ block L v p) :
      ‖F (v i) - roundLine e i‖^2 ≤ ∑ j, (1.6 * f i j ^ 2 + (8/3)* g i j ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq,roundLine,dif_neg (mem_sdiff.mp hi).2]
    refine sum_le_sum fun j _ => ?_
    change ((F (v i)) j - half ⟪v i,rows e v j⟫)^2 ≤ _
    rw [show (F (v i)) j - half ⟪v i,rows e v j⟫ = f i j + g i j by dsimp [f,g]; ring]
    nlinarith [sq_nonneg (3 * f i j - 5 * g i j)]
  have hx := sum_le_sum he
  simp only [sum_add_distrib,← mul_sum] at hx
  unfold f g at hx
  linarith only [hx,hf.projection_cost h,h.sign_cost hf.pivot e]

theorem Lines.assigned (h : Lines L v m a d) :
    ∃ (F : Frame) (w : ι → E), (∀ i, short ((2:ℝ) • w i)) ∧
      error L (F ∘ v) w < 0.088 := by
  obtain ⟨p,e,F,hf⟩ := h.good
  refine ⟨F,roundLine e,round_short e,?_⟩
  rw [error,← sum_sdiff (block_sub (v := v) hf.pivot)]
  simp only [Function.comp_apply]
  linarith only [hf.inside,hf.outside h]

#print axioms Lines.assigned
end D4.Pin
