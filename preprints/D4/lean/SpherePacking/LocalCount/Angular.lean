import AngularBase
/-! The bound E ≤ 9σ/4 on the angular excess of the inner directions under
    a cosine cap (`angularUpper`), and the form in which a marked row
    certificate is used (`marked`). The definitions are in `AngularBase`. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*} [DecidableEq ι]

namespace Split
variable {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}
variable (h : Split S P Q t b)
include h

lemma angularUpper (sym : ∀ i ∈ P, ∀ j ∈ P, t i j = t j i)
    (proj : Transverse P t) (cap : between P t maxCap) :
    energy P t ≤ 9*sigma P b/4 := by
  have row (i : ι) (hi : i ∈ P) :
      (∑ j ∈ P, charge t b i j) ≤ 9*(rad (b i)-2) := by
    have x : ((near P t i).card:ℝ) ≤ 9 := by exact_mod_cast nine proj cap i hi
    unfold charge
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right x (h.radialCost i hi)
  have tot : (∑ i ∈ P, ∑ j ∈ P, charge t b i j) ≤ 9 * sigma P b := by
    rw [sigma,mul_sum]
    exact sum_le_sum row
  have step (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ P) :
      4 * excess t i j ≤ charge t b i j + charge t b j i := by
    unfold excess charge
    simp only [sym j hj i hi, ne_comm (a:=j) (b:=i)]
    split
    · rename_i a
      have u := h.inner i hi
      have v := h.inner j hj
      linarith only [h.sep i u j v a.1, capPair (h.radBounds i u).1 (h.radBounds j v).1]
    · norm_num
  have sub : 4*(∑ i ∈ P, ∑ j ∈ P, excess t i j) ≤
      (∑ i ∈ P, ∑ j ∈ P, charge t b i j) +
      (∑ i ∈ P, ∑ j ∈ P, charge t b j i) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => sum_le_sum (step i hi)
  rw [sum_comm (f:=fun i j => charge t b j i)] at sub
  unfold energy
  linarith only [sub,tot]

lemma marked {k q U c b₀ b₁ L v : ℝ}
    (row : Row P Q t c b₀ b₁ L v) (kp : 0 < k) (kt : k ≤ 1) (kq : k^3 ≤ q)
    (mq : loss P b ≤ q) (radial : 2 + sigma P b ≤ U)
    (innerCap : U ≤ 4*c) (ur : U ≤ R)
    (end₀ : cap U 2.82843 ≤ b₀) (end₁ : cap U (2.82843-0.82842*k) ≤ b₁) :
    ∃ n : ℝ, 0 ≤ n ∧ (loss P b)^2 ≤ q^2*n^3 ∧
      L+(1-n)*v < energy P t := by
  obtain ⟨a,bds,one,cube⟩ := amplitudes Q b (fun j hj => (h.pos j (h.outer j hj)).le)
    kp kq (h.balance.le.trans mq)
  rw [h.balance] at cube
  obtain ⟨s₁,s₂⟩ := sumBound h.rest one
  refine ⟨_,normNonneg Q a,cube, row a h.size h.rest (fun j hj =>
    ⟨(bds j hj).1,(bds j hj).2.1⟩) one s₁ (by linarith only [one,s₂])
    (h.ppCap (radial.trans innerCap)) h.qqCap ?_⟩
  intro i hi j hj
  have u := h.inner i hi
  have w := h.outer j hj
  obtain ⟨lo,up,ab⟩ := bds j hj
  exact (h.sep i u j w (by intro e; subst j; exact disjoint_left.mp h.dis hi hj)).trans
    (capMarked (h.pos i u).le (h.top i u) (h.pos j w).le (h.top j w)
      ((h.oneRadius i hi).trans radial) ur kt lo up ab end₀ end₁)

end Split
#print axioms Split.angularUpper
#print axioms Split.marked
end D4
