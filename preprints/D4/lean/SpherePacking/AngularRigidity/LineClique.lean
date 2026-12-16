import LineResidual

/-!
# A cubic graph of small squared defect splits into four-element cliques

The defect of two adjacent rows is their closed overlap minus four.
Unequal adjacent rows force two such negative entries in each of at
least four rows. Integrality and zero row sums then cost at least 16.
Paper: rounding twelve lines to three cliques, `pair:lines`.
-/

noncomputable section
namespace D4.Pin
open D4.Rigidity Finset

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}
  {i j k : ι}

def block (L : Finset ι) (v : ι → E) (i : ι) := insert i (neighbors L v i)

lemma self_block (L : Finset ι) (v : ι → E) (i : ι) : i ∈ block L v i := mem_insert_self ..

lemma block_sub (hi : i ∈ L) : block L v i ⊆ L :=
  insert_subset hi (filter_subset ..)

lemma in_block (hj : j ∈ L) : j ∈ block L v i ↔ i=j ∨ 1/2 < entry v i j := by
  simp [block,neighbors,hj,eq_comm]

lemma swap_block (hi : i ∈ L) (hj : j ∈ L) : j ∈ block L v i ↔ i ∈ block L v j := by
  rw [in_block hj,in_block hi,entry_symm v i j,eq_comm]

lemma Lines.four (h : Lines L v m a d) (hi : i ∈ L) : (block L v i).card = 4 := by
  have hn : i ∉ neighbors L v i := by norm_num [neighbors,entry_diag]
  rw [block,card_insert_of_notMem hn,h.degree hi]

lemma chi_block (hj : j ∈ L) :
    (if j ∈ block L v i then (1:ℝ) else 0) = edge v i j + if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j; rw [edge_diag,if_pos (self_block ..)]; norm_num
  simp [in_block hj,e,edge,adj]

lemma overlap (hi : i ∈ L) (hj : j ∈ L) :
    defect L v i j = ((block L v i ∩ block L v j).card:ℝ) -
      if j ∈ block L v i then 4 else 0 := by
  have h1 : ((block L v i ∩ block L v j).card:ℝ) =
      ∑ k ∈ L, (if k ∈ block L v i then (1:ℝ) else 0) *
        (if k ∈ block L v j then (1:ℝ) else 0) := by
    have he : (block L v i ∩ block L v j) = L.filter fun k => k ∈ block L v i ∩ block L v j := by
      ext k
      simp only [mem_filter]
      exact ⟨fun h => ⟨block_sub hi (mem_inter.mp h).1,h⟩,And.right⟩
    rw [he,← sum_boole]
    exact sum_congr rfl fun k _ => by simp only [mem_inter]; split_ifs <;> simp_all
  have h2 : ((block L v i ∩ block L v j).card:ℝ) =
      comp L (edge v) (edge v) i j + edge v i j + (edge v i j + if i=j then 1 else 0) := by
    have he (k) (hk : k ∈ L) :
        (if k ∈ block L v i then (1:ℝ) else 0) * (if k ∈ block L v j then (1:ℝ) else 0) =
        (edge v i k * edge v k j + if k=j then edge v i k else 0) +
          if k=i then edge v k j + (if k=j then 1 else 0) else 0 := by
      simp only [chi_block hk,edge_symm v j k,eq_comm (a := i) (b := k),
          eq_comm (a := j) (b := k)]
      split_ifs <;> ring
    rw [h1,sum_congr rfl he]
    simp only [comp,sum_add_distrib,sum_ite_eq',if_pos hi,if_pos hj]
  have he : (if j ∈ block L v i then (4:ℝ) else 0) =
      4 * (edge v i j + if i=j then 1 else 0) := by
    rw [← chi_block hj]; split <;> norm_num
  rw [h2,he,defect]
  split <;> ring

lemma Lines.defect_sum (h : Lines L v m a d) (hi : i ∈ L) :
    ∑ j ∈ L, defect L v i j = 0 := by
  have he (k) (hk : k ∈ L) : (∑ j ∈ L, edge v k j) = 3 := by
    rw [count_edges,h.degree hk]; norm_num
  have h1 : (∑ j ∈ L, comp L (edge v) (edge v) i j) = 9 := by
    unfold comp
    rw [sum_comm]
    trans ∑ k ∈ L, edge v i k * 3
    · exact sum_congr rfl fun k hk => by rw [← mul_sum, he k hk]
    rw [← sum_mul,he i hi]; norm_num
  simp only [defect,sum_sub_distrib,h1,← mul_sum,he i hi,sum_ite_eq,if_pos hi]
  norm_num

lemma step_nonneg (hi : i ∈ L) (hj : j ∈ L) :
    0 ≤ defect L v i j ^ 2 - defect L v i j := by
  rw [overlap hi hj]
  let n := (block L v i ∩ block L v j).card
  change 0 ≤ ((n:ℝ) - _)^2 - ((n:ℝ) - _)
  split
  · rcases le_or_gt n 4 with hn|hn
    · nlinarith [show (n:ℝ) ≤ 4 by exact_mod_cast hn]
    nlinarith [show (5:ℝ) ≤ n by exact_mod_cast hn]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

lemma Lines.step_two (h : Lines L v m a d) (hi : i ∈ L)
    (hj : j ∈ block L v i) (hne : block L v i ≠ block L v j) :
    2 ≤ defect L v i j ^ 2 - defect L v i j := by
  have hj' := block_sub hi hj
  have hs : (block L v i ∩ block L v j).card < 4 := by
    by_contra! hb
    have hi1 := eq_of_subset_of_card_le (inter_subset_left : block L v i ∩ block L v j ⊆ block L v i)
      ((h.four hi).le.trans hb)
    have hj1 := eq_of_subset_of_card_le (inter_subset_right : block L v i ∩ block L v j ⊆ block L v j)
      ((h.four hj').le.trans hb)
    exact hne (hi1.symm.trans hj1)
  rw [overlap hi hj',if_pos hj]
  have : ((block L v i ∩ block L v j).card:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hs
  nlinarith

lemma Lines.row_cost (h : Lines L v m a d) (hi : i ∈ L)
    (hj : j ∈ block L v i) (hne : block L v i ≠ block L v j) :
    4 ≤ ∑ k ∈ L, defect L v i k ^ 2 := by
  have hj' := block_sub hi hj
  have hk : ∃ k ∈ block L v i, k ∉ block L v j := by
    by_contra! hb
    exact hne (eq_of_subset_of_card_le hb (by rw [h.four hi,h.four hj']))
  obtain ⟨k,hk,hkn⟩ := hk
  have hk' := block_sub hi hk
  have he : block L v i ≠ block L v k := by
    intro e
    rw [e] at hj
    exact hkn ((swap_block hk' hj').mp hj)
  have hkne : k ≠ j := by rintro rfl; exact hkn (self_block ..)
  let w := fun r => defect L v i r ^ 2 - defect L v i r
  have hb : w j + w k ≤ ∑ r ∈ L, w r := by
    rw [← add_sum_erase _ _ hj']
    exact add_le_add_right
      (single_le_sum (fun r hr => step_nonneg hi (mem_of_mem_erase hr))
        (mem_erase.mpr ⟨hkne,hk'⟩)) _
  simp only [w,sum_sub_distrib,h.defect_sum hi] at hb
  linarith only [hb,h.step_two hi hj hne,h.step_two hi hk he]

theorem Lines.clique (h : Lines L v m a d) (hi : i ∈ L)
    (hj : j ∈ block L v i) : block L v i = block L v j := by
  by_contra hne
  have hb (k) (hk : k ∈ block L v i) : 4 ≤ ∑ r ∈ L, defect L v k r ^ 2 := by
    have hk' := block_sub hi hk
    by_cases e : block L v i = block L v k
    · exact h.row_cost hk' (e ▸ hj) (e.symm.trans_ne hne)
    exact h.row_cost hk' ((swap_block hi hk').mp hk) (Ne.symm e)
  have hl := sum_le_sum hb
  rw [sum_const,h.four hi] at hl
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun k => ∑ r ∈ L, defect L v k r ^ 2)
    (block_sub (v := v) hi) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have ht := h.small_defect
  unfold sqnorm double at ht
  norm_num at hl
  linarith

#print axioms Lines.clique
end D4.Pin
