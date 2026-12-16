import LineBest
import LineClique

/-! # A clique of four lines with a good orthogonal frame
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L J : Finset ι} {v m : ι → E} {a d : ι → ℝ}

omit [DecidableEq ι] in
lemma sum_enum (e : D ≃ J) (f : ι → ℝ) : ∑ i, f (e i) = ∑ j ∈ J, f j := by
  have h := e.sum_comp (fun i => f i.val)
  rw [univ_eq_attach,sum_attach] at h
  exact h

lemma Lines.block_total (h : Lines L v m a d) (f : ι → ℝ) :
    ∑ i ∈ L, ∑ j ∈ block L v i, f j = 4 * ∑ i ∈ L, f i := by
  have he (i) (hi : i ∈ L) :
      ∑ j ∈ block L v i, f j = ∑ j ∈ L, if i ∈ block L v j then f j else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    rw [mem_filter]
    exact ⟨fun hj => ⟨block_sub hi hj,(swap_block hi (block_sub hi hj)).mp hj⟩,
      fun hj => (swap_block hi hj.1).mpr hj.2⟩
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h1 : (L.filter fun i => i ∈ block L v j) = block L v j := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi => ⟨block_sub hj hi,hi⟩⟩
  rw [← sum_filter,h1,sum_const,h.four hj]
  norm_num

lemma Lines.choose (h : Lines L v m a d) :
    ∃ p ∈ L, T (block L v p) v < 0.08 := by
  let f := fun i => ∑ j ∈ L, smooth (entry v i j)
  have hb (i) (hi : i ∈ L) : T (block L v i) v ≤ ∑ j ∈ block L v i, f j := by
    unfold T double
    refine sum_le_sum fun j _ => ?_
    exact sum_le_sum_of_subset_of_nonneg (block_sub hi) (fun _ _ _ => smooth_nonneg _)
  by_contra! hn
  have hx := sum_le_sum (s := L) (fun i hi => (hn i hi).trans (hb i hi))
  rw [sum_const,h.card,h.block_total] at hx
  norm_num at hx
  have : (∑ j ∈ L, f j) = T L v := rfl
  linarith only [this,hx,h.funds,h.H_nonneg,h.Y_nonneg]

def rows (e : D ≃ J) (v : ι → E) : D → E := fun i => v (e i)

lemma Lines.group_error (h : Lines L v m a d) {p : ι} (hp : p ∈ L)
    (e : D ≃ (block L v p)) :
    2 * sqnorm univ (gramDiff (rows e v)) ≤ T (block L v p) v := by
  have he : T (block L v p) v =
      double univ (fun i j => smooth (entry v (e i) (e j))) := by
    rw [T,double,double]
    rw [← sum_enum e]
    exact sum_congr rfl fun i _ => (sum_enum e (fun j => smooth (entry v (e i) j))).symm
  rw [he,sqnorm,double,double,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi := block_sub hp (e i).property
  have hj := block_sub hp (e j).property
  by_cases heq : i=j
  · subst j
    simp [gramDiff,rows,h.unit _ hi,entry_diag,smooth]
  have hn : (e i).val ≠ (e j).val := fun ht => heq (e.injective (Subtype.ext ht))
  have h1 : (e j).val ∈ block L v (e i) := by
    rw [← h.clique hp (e i).property]
    exact (e j).property
  have hc := ((in_block hj).mp h1).resolve_left hn
  have hs := le_max_right (0:ℝ) (entry v (e i) (e j) * (1-entry v (e i) (e j)))
  have hk := mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr (entry_top v (e i) (e j)))
  simp only [gramDiff,if_neg heq,rows,entry,if_neg hn,smooth] at hs hk ⊢
  linarith

structure GoodFrame (L : Finset ι) (v : ι → E) (p : ι)
    (e : D ≃ (block L v p)) (F : Frame) : Prop where
  pivot : p ∈ L
  small : error univ (F ∘ rows e v) std < 0.0112

theorem Lines.good (h : Lines L v m a d) :
    ∃ (p : ι) (e : D ≃ (block L v p)) (F : Frame), GoodFrame L v p e F := by
  obtain ⟨p,hp,ht⟩ := h.choose
  let e := (Finset.equivFinOfCardEq (h.four hp)).symm
  obtain ⟨F,hF⟩ := polar (rows e v) (by linarith [h.group_error hp e])
  exact ⟨p,e,F,hp,hF⟩

#print axioms Lines.good
end D4.Pin
