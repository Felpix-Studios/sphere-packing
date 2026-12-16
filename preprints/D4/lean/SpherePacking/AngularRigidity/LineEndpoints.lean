import LineAssign

/-! # Transfer the rounded line estimates to the 24 original sites
Paper: pairing and rigidity near the regular 24-cell, `pair:statement`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L P : Finset ι} {u v m w : ι → E}
    {a d : ι → ℝ} {f : ι → ι}

lemma Pairs.extend (h : Pairs P L f u) (w : ι → E) :
    ∃ z : ι → E, ∀ i ∈ L, z i = w i ∧ z (f i) = -w i := by
  classical
  let g (y : ι) := if t : ∃ i ∈ L, f i = y then t.choose else y
  have hg (i) (hi : i ∈ L) : g (f i) = i := by
    have t : ∃ k ∈ L, f k = f i := ⟨i,hi,rfl⟩
    simp only [g,dif_pos t]
    exact h.inj t.choose_spec.1 hi t.choose_spec.2
  refine ⟨fun y => if y ∈ L then w y else -w (g y),?_⟩
  intro i hi
  have hn : f i ∉ L := fun he => h.opposite he hi rfl
  simp [hi,hn,hg i hi]

lemma endpoint_error (x y z : E) (t : ℝ) (F : Frame)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h1 : t^2 + ‖x‖^2 = 1)
    (h2 : t ≤ 1) (h3 : 1-t ≤ 0.501*‖x‖^2) :
    ‖F (x + t • y) - z‖^2 + ‖F (x - t • y) - -z‖^2 ≤
    2.01 * ‖x‖^2 + 2 * ‖F y-z‖^2 := by
  have he : ‖F (x + t • y) - z‖^2 + ‖F (x - t • y) - -z‖^2 =
      4*(1-t)+2*t*‖F y-z‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,
      F.norm_map,F.norm_map,F.norm_map,hy,hz,norm_neg,hz,norm_add_sq_real,
      norm_sub_sq_real,norm_smul,hy,Real.norm_eq_abs,mul_one,sq_abs,map_add,map_sub,
      map_smul,inner_add_left,inner_neg_right,inner_sub_left,real_inner_smul_left]
    linarith
  rw [he]
  linarith only [h3,sq_nonneg ‖x‖,mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖F y-z‖)]

open scoped Classical in
theorem Pairs.rounded (hp : Pairs P L f u) (h : Lines L v m a d) (hu : Endpoints L f u v m a) :
    ∃ (F : Frame) (z : ι → E), (∀ i ∈ P, short ((2:ℝ) • z i)) ∧
      error P (F ∘ u) z < 0.187 := by
  obtain ⟨F,w,hw,he⟩ := h.assigned
  obtain ⟨z,hz⟩ := hp.extend w
  refine ⟨F,z,?_,?_⟩
  · intro i hi
    rw [← hp.cover] at hi
    rcases mem_union.mp hi with hl|hl
    · rw [(hz i hl).1]; exact hw i
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    rw [(hz k hk).2,smul_neg]
    exact short_neg (hw k)
  have ha (i) (hi : i ∈ L) : ‖F (u i)-z i‖^2 + ‖F (u (f i))-z (f i)‖^2 ≤
      2.01 * ‖m i‖^2 + 2 * ‖F (v i)-w i‖^2 := by
    have hn := (hw i).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2) ] at hn
    rw [(hu i hi).1,(hu i hi).2,(hz i hi).1,(hz i hi).2]
    exact endpoint_error _ _ _ _ F (h.unit i hi) (by linarith)
      (h.balance i hi) (h.scale i hi).2.1 (h.scale i hi).2.2
  have hb := sum_le_sum ha
  rw [sum_add_distrib (s := L) (f := fun i => 2.01 * ‖m i‖ ^ 2),← mul_sum,← mul_sum] at hb
  rw [error,hp.group]
  simp only [error, Function.comp_apply] at he ⊢
  linarith only [hb,he,h.mid]

#print axioms Pairs.rounded
end D4.Pin
