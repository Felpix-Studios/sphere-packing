import PinFinite

/-!
# Extracting twelve oriented pairs from the matching credit

A credit is positive exactly below cosine −.99. The ordered sum includes
the diagonal, whose credit is zero. A lower bound strictly above 22
forces all 24 sites to be paired.
Paper: pairing and rigidity near the regular 24-cell, `pair:statement`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

def credit (t : ℝ) := max 0 (1-100*(1+t))

def totalCredit {ι : Type*} (P : Finset ι) (u : ι → E) :=
  ∑ i ∈ P, ∑ j ∈ P, credit ⟪u i,u j⟫

lemma credit_nonneg (t : ℝ) : 0 ≤ credit t := le_max_left ..
lemma credit_pos {t : ℝ} : 0 < credit t ↔ t < -0.99 := by
  rw [credit,lt_max_iff]
  constructor
  · rintro (h|h) <;> linarith
  · exact fun h => Or.inr (by linarith)
lemma credit_value {t : ℝ} (h : 0 < credit t) : credit t = 1-100*(1+t) :=
  max_eq_right (by linarith [credit_pos.mp h])
lemma credit_at_most {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : credit ⟪x,y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy] at h
  exact max_le (by norm_num) (by linarith [neg_le_abs ⟪x,y⟫])

variable {ι : Type*} {P L : Finset ι} {u : ι → E} {m : ι → ι}

lemma positive_partner_unique (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hc : between P (dots u) (20001/40000)) {i j k : ι}
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (hij : 0 < credit ⟪u i,u j⟫) (hik : 0 < credit ⟪u i,u k⟫) : j = k := by
  have small {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 < credit ⟪x,y⟫) :
      ‖x+y‖ < 0.15 := by
    have h1 := norm_add_sq_real x y
    rw [hx,hy] at h1
    nlinarith [credit_pos.mp h]
  have ht := norm_sub_le (u i + u j) (u i + u k)
  rw [add_sub_add_left_eq_sub] at ht
  have h1 := small (hu _ hi) (hu _ hj) hij
  have h2 := small (hu _ hi) (hu _ hk) hik
  by_contra hne
  have h3 := hc j hj k hk hne
  unfold dots at h3
  have he := norm_sub_sq_real (u j) (u k)
  rw [hu _ hj,hu _ hk] at he
  nlinarith [norm_nonneg (u j-u k)]

lemma rank_exists (P : Finset ι) : ∃ g : ι → ℕ, Set.InjOn g (P : Set ι) := by
  classical
  let g : ι → ℕ := fun i => if h : i ∈ P then (P.equivFin ⟨i,h⟩).val else 0
  refine ⟨g,?_⟩
  intro i hi j hj he
  have h1 : i ∈ P := hi
  have h2 : j ∈ P := hj
  simp only [g,dif_pos h1,dif_pos h2] at he
  exact congrArg Subtype.val (P.equivFin.injective (Fin.ext he))

def oriented (u : ι → E) (g : ι → ℕ) (i j : ι) : ℝ :=
  if g i < g j then credit ⟪u i,u j⟫ else 0

lemma credit_oriented (hu : ∀ i ∈ P, ‖u i‖ = 1)
    {g : ι → ℕ} (hg : Set.InjOn g (P : Set ι)) :
    totalCredit P u = 2 * ∑ i ∈ P, ∑ j ∈ P, oriented u g i j := by
  have h (i) (hi : i ∈ P) (j) (hj : j ∈ P) :
      credit ⟪u i,u j⟫ = oriented u g i j + oriented u g j i := by
    rcases lt_trichotomy (g i) (g j) with hl|he|hl
    · simp [oriented,hl,hl.not_gt]
    · have hij := hg hi hj he
      subst j
      norm_num [oriented,real_inner_self_eq_norm_sq,hu i hi,credit]
    simp [oriented,hl,hl.not_gt,real_inner_comm (u j) (u i)]
  calc
    _ = ∑ i ∈ P, ∑ j ∈ P, (oriented u g i j + oriented u g j i) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i hi j hj
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => oriented u g j i),two_mul]

variable [DecidableEq ι]

structure Pairs (P L : Finset ι) (m : ι → ι) (u : ι → E) : Prop where
  card : L.card = 12
  inj : Set.InjOn m (L : Set ι)
  dis : Disjoint L (L.image m)
  cover : L ∪ L.image m = P
  pos : ∀ i ∈ L, 0 < credit ⟪u i,u (m i)⟫
  cost : (∑ i ∈ L, (1+⟪u i,u (m i)⟫)/2) < 0.005

lemma extract_pairs (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hc : between P (dots u) (20001/40000)) (hp : P.card = 24)
    (hcredit : 22 < totalCredit P u) :
    ∃ L m, Pairs P L m u := by
  classical
  obtain ⟨g,hg⟩ := rank_exists P
  let R (i : ι) := ∃ j ∈ P, g i < g j ∧ 0 < credit ⟪u i,u j⟫
  let L := P.filter R
  let m (i : ι) := if h : R i then h.choose else i
  have sub : L ⊆ P := filter_subset _ _
  have hm (i) (hi : i ∈ L) :
      m i ∈ P ∧ g i < g (m i) ∧ 0 < credit ⟪u i,u (m i)⟫ := by
    have hr : R i := (mem_filter.mp hi).2
    simp only [m,dif_pos hr]
    exact hr.choose_spec
  have hi : Set.InjOn m (L : Set ι) := by
    intro i hi j hj he
    apply positive_partner_unique hu hc (hm i hi).1 (sub hi) (sub hj)
    · rw [real_inner_comm]; exact (hm i hi).2.2
    rw [he,real_inner_comm]
    exact (hm j hj).2.2
  have hd : Disjoint L (L.image m) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have he : i = m (m i) := positive_partner_unique hu hc (sub hj) (sub hi) (hm _ hj).1
      (by rw [real_inner_comm]; exact (hm i hi).2.2) (hm _ hj).2.2
    exact (lt_irrefl (g i)) (lt_of_lt_of_eq ((hm i hi).2.1.trans (hm _ hj).2.1)
      (congrArg g he.symm))
  have hs : L ∪ L.image m ⊆ P :=
    union_subset sub (image_subset_iff.mpr fun i h => (hm i h).1)
  have hc' : (L ∪ L.image m).card = L.card + L.card := by
    rw [card_union_of_disjoint hd,card_image_of_injOn hi]
  have hsum : (∑ i ∈ P, ∑ j ∈ P, oriented u g i j) =
      ∑ i ∈ L, credit ⟪u i,u (m i)⟫ := by
    rw [← sum_subset sub (by
      intro i hi hn
      apply sum_eq_zero
      intro j hj
      unfold oriented
      split
      · rename_i hlt
        exact le_antisymm (le_of_not_gt fun h => hn
          (mem_filter.mpr ⟨hi,j,hj,hlt,h⟩)) (credit_nonneg _)
      rfl)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem _ (hm i hi).1]
    · exact if_pos (hm i hi).2.1
    intro j hj hne
    unfold oriented
    split
    · exact le_antisymm (le_of_not_gt fun h => hne (positive_partner_unique hu hc
        (sub hi) hj (hm i hi).1 h (hm i hi).2.2)) (credit_nonneg _)
    rfl
  rw [credit_oriented hu hg,hsum] at hcredit
  have hupp : (∑ i ∈ L, credit ⟪u i,u (m i)⟫) ≤ L.card := by
    simpa using sum_le_sum (s := L)
      (fun i hi => credit_at_most (hu i (sub hi)) (hu _ (hm i hi).1))
  have hlow : 11 < L.card := by exact_mod_cast (show (11:ℝ) < L.card by linarith)
  have hu' := card_le_card hs
  have hn : L.card = 12 := by omega
  refine ⟨L,m,hn,hi,hd,eq_of_subset_of_card_le hs (by omega),fun i h => (hm i h).2.2,?_⟩
  have hh : (∑ i ∈ L, credit ⟪u i,u (m i)⟫) =
      ∑ i ∈ L, (1-100*(1+⟪u i,u (m i)⟫)) :=
    sum_congr rfl fun i hi => credit_value (hm i hi).2.2
  rw [hh,sum_sub_distrib,sum_const,hn,← mul_sum] at hcredit
  rw [← sum_div]
  norm_num at hcredit
  linarith

#print axioms extract_pairs
end D4.Pin
