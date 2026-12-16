import LineMatch
import CountPureForms

/-! # Exact budget of the antipodal matching charge -/
noncomputable section
namespace D4.Pin.Charge
open D4.Rigidity Finset
open scoped RealInnerProductSpace

def alpha : ℝ := (931686048952910/1000000000000000)^2
def q : ℝ := (19737220982466/1000000000000000)^2
def rate : ℝ := 1 + 231 * alpha / 1600
def upper : ℝ := 20001/40000
def fee3 : ℝ := 1/800000
def fee4 : ℝ := 1/1000000000
def toll (x : ℝ) : ℝ := q * (1/23 - credit x) - rate * max 0 (x-1/2)

lemma qpos : 0 < q := by norm_num [q]
lemma rpos : 0 < rate := by norm_num [rate,alpha]
lemma budget : 9*rate/40000 + 92*fee3 + 10626*fee4 < q := by
  norm_num [q,rate,alpha,fee3,fee4]

variable {ι : Type*} [DecidableEq ι] {P S : Finset ι} {u : ι → E} {d : Angular.Pure ι}

structure Rows (P : Finset ι) (u : ι → E) (d : Angular.Pure ι) : Prop where
  positive : 0 ≤ Angular.pureSum P d
  signs : Angular.Signs P d fee3 fee4
  price : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → d.price {i,j} = toll ⟪u i,u j⟫

lemma Rows.toll_sum (h : Rows P u d) (hu : ∀ i ∈ P, ‖u i‖ = 1) (hp : P.card = 24) :
    (∑ I ∈ P.powersetCard 2, d.price I) =
      q * (12-totalCredit P u/2) - rate * energy P (dots u) := by
  have he (i) (hi : i ∈ P) (j) (hj : j ∈ P.erase i) :
      d.price {i,j} = q * (1/23 - credit ⟪u i,u j⟫) - rate * excess (dots u) i j := by
    have ne := (mem_erase.mp hj).1.symm
    rw [h.price i hi j (mem_erase.mp hj).2 ne,toll,excess]
    unfold dots
    by_cases h1 : 1/2 < ⟪u i,u j⟫
    · rw [if_pos ⟨ne,h1⟩,max_eq_right (sub_nonneg.mpr h1.le)]
    rw [if_neg (fun he => h1 he.2),max_eq_left (sub_nonpos.mpr (le_of_not_gt h1))]
  have hc (i) (hi : i ∈ P) :
      (∑ j ∈ P.erase i, credit ⟪u i,u j⟫) = ∑ j ∈ P, credit ⟪u i,u j⟫ := by
    rw [← sum_erase_add _ _ hi]
    norm_num [credit,hu i hi]
  have hm : (∑ i ∈ P, ∑ _ ∈ P.erase i, (1/23:ℝ)) = 24 := by
    trans ∑ _ ∈ P, (1:ℝ)
    · exact sum_congr rfl fun i hi => by rw [sum_const,card_erase_of_mem hi,hp]; norm_num
    rw [sum_const,hp]; norm_num
  have h1 := sum_congr (s₁ := P) (s₂ := P) rfl fun i hi => sum_congr rfl (he i hi)
  rw [Incidence.sumPairs] at h1
  have h2 := sum_congr (s₁ := P) (s₂ := P) rfl hc
  simp only [sum_sub_distrib,← mul_sum,Angular.offExcess,hm,h2] at h1
  unfold totalCredit
  linarith only [h1]

theorem Rows.credit (h : Rows P u d) (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hp : P.card = 24) (he : energy P (dots u) < 9/40000) : 22 < totalCredit P u := by
  have h1 := Angular.pureCost hp h.signs
  rw [h.toll_sum hu hp] at h1
  by_contra! hc
  linarith only [h1,budget,h.positive,mul_le_mul_of_nonneg_left hc qpos.le,
    mul_lt_mul_of_pos_left he rpos]

theorem from_rows (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (h : ∀ P ⊆ S, P.card = 24 → between P (dots u) upper → ∃ d, Rows P u d) :
    Short.SmallPairing S (dots u) (regular S u) := by
  apply from_credit hu
  intro P hs hp hc he
  obtain ⟨d,hd⟩ := h P hs hp hc
  exact hd.credit (fun i hi => hu i (hs hi)) hp he

#print axioms budget
#print axioms from_rows
end D4.Pin.Charge
