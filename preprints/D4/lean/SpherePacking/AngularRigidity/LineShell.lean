import LineAssign

/-! # Recovering all 24 shell elements from the assigned points
Paper: pairing and rigidity near the regular 24-cell, `pair:statement`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

lemma short_unit {x : E} (hx : short ((2:ℝ) • x)) : ‖x‖ = 1 := by
  have h := hx.2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

def signPoint (s : D → Bool) : E := WithLp.toLp 2 fun i => if s i then -1 else 1
def axisPoint (u : D × Bool) : E := if u.2 then -axis u.1 else axis u.1

open scoped Classical in
def labels : Finset E := (univ.image signPoint) ∪ (univ.image axisPoint)

lemma labels_size : labels.card ≤ 24 := by
  unfold labels
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp [D]

lemma integer_entry {x : E} (hc : common x) (i : D) :
    x i = -2 ∨ x i = 2 ∨ (x i)^2 ≤ 1 ∨ 4 < (x i)^2 := by
  obtain ⟨k,b,hk⟩ := hc
  let z := 2*k i+b
  have he : x i = (z:ℝ) := by rw [hk]; dsimp [z]; push_cast; rfl
  rw [he]
  change (z:ℝ) = -2 ∨ (z:ℝ) = 2 ∨ (z:ℝ)^2 ≤ 1 ∨ 4 < (z:ℝ)^2
  have hs : z = -2 ∨ z = 2 ∨ z^2 ≤ 1 ∨ 4 < z^2 := by
    rcases lt_trichotomy z (-2) with h|h|h
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))
    · exact Or.inl h
    rcases lt_trichotomy z 2 with g|g|g
    · exact Or.inr (Or.inr (Or.inl (by
        have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases this with h|h|h <;> rw [h] <;> norm_num)))
    · exact Or.inr (Or.inl g)
    exact Or.inr (Or.inr (Or.inr (by nlinarith)))
  rcases hs with hs | hs | hs | hs
  · left; exact_mod_cast hs
  · right; left; exact_mod_cast hs
  · right; right; left; exact_mod_cast hs
  right; right; right; exact_mod_cast hs

lemma labels_complete {x : E} (hx : short x) : x ∈ labels := by
  classical
  have hn : ∑ i, (x i)^2 = 4 := by rw [← EuclideanSpace.real_norm_sq_eq,hx.2]; norm_num
  have hh (i : D) : (x i)^2 ≤ 4 := by
    rw [← hn]; exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  by_cases h : ∃ i : D, (x i)^2 = 4
  · obtain ⟨i,hi⟩ := h
    have h0 (j : D) (hj : j ≠ i) : x j = 0 := by
      have he := single_le_sum (f := fun k => (x k)^2)
        (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hj,mem_univ j⟩)
      rw [← add_sum_erase _ (fun k => (x k)^2) (mem_univ i)] at hn
      nlinarith
    apply mem_union_right
    have hs : x i = -2 ∨ x i = 2 := by
      have he : (x i+2)*(x i-2) = 0 := by nlinarith
      rcases mul_eq_zero.mp he with he|he
      · left; linarith
      right; linarith
    rcases hs with hs|hs
    · have he : axisPoint (i,true) = x := by
        ext j
        by_cases e : j=i
        · simp [axisPoint,e,hs]
        simp [axisPoint,e,h0 j e]
      exact mem_image.mpr ⟨(i,true),mem_univ _,he⟩
    · have he : axisPoint (i,false) = x := by
        ext j
        by_cases e : j=i
        · simp [axisPoint,e,hs]
        simp [axisPoint,e,h0 j e]
      exact mem_image.mpr ⟨(i,false),mem_univ _,he⟩
  push Not at h
  have hu (i : D) : (x i)^2 ≤ 1 := by
    rcases integer_entry hx.1 i with h1|h1|h1|h1
    · exfalso; exact h i (by rw [h1]; norm_num)
    · exfalso; exact h i (by rw [h1]; norm_num)
    · exact h1
    exact False.elim ((hh i).not_gt h1)
  have he (i : D) : (x i)^2 = 1 := by
    have hb := single_le_sum (f := fun j => 1 - (x j)^2)
      (fun j _ => sub_nonneg.mpr (hu j)) (mem_univ i)
    rw [sum_sub_distrib,hn,sum_const] at hb
    norm_num [D] at hb
    nlinarith [hu i,sq_abs (x i)]
  apply mem_union_left
  let s := fun i => decide (x i < 0)
  refine mem_image.mpr ⟨s,mem_univ _,?_⟩
  ext i
  by_cases hi : x i < 0
  · simp [s,signPoint,hi]; nlinarith [he i]
  simp [s,signPoint,hi]; nlinarith [he i]

#print axioms labels_complete
end D4.Pin
