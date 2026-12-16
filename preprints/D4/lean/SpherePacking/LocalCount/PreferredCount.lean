import Bottom
import RowTwo

/-! # The local count at exact mass

This module assembles the cubic count at one center for a star of mass 24.
With D the omitted mass (`loss P b`), σ the inner
excess (`sigma P b`) and E the angular excess (`energy P t`):

1. dispersion gives D < .16 (`Split.low`);
2. row II alone gives D < .02, hence σ ≤ .27803 D < .0055606 (`Split.shortII`,
   in `RowTwo`);
3. the upper bound (U) gives 𝓜 ≤ E + .000407 ≤ 9σ/4 + .000407;
4. inequality (L) and the single-site bound give σ < .0001 (`bottom`);
5. the pairing step finishes (`Cert.pairing`).

`Cert` lists the certificate assertions, and `normalized`, `cubic` and
`iff_regular` are the conclusions. -/
noncomputable section
namespace D4
open Finset

namespace Short

variable {ι : Type*} [DecidableEq ι]

/-- The certificate assertions used at exact mass: the dispersion bound,
    marked row II, the upper bound (U), inequality (L), the single-site
    bound, and the pairing step. The variable b is the inward fraction, the
    cube root of the weight, so rad (b i) is the radius. -/
structure Cert (S : Finset ι) (t : ι → ι → ℝ) (regular : Prop) : Prop where
  dispersion : ∀ b, Feasible S t b → mass S b = 24 → S.card ≤ 78 →
    spread S b < 0.255
  rows : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → Q.card ≤ 54 →
    Row P Q t 0.514846 0.70741 0.59407 0.13559 (-0.155143)
  upper : ∀ P ⊆ S, P.card = 24 → between P t 0.503 →
    harm P t kernel ≤ energy P t + 0.000407
  exterior : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → Exterior P Q t
  single : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → ∀ e ∈ Q, Single P t e
  pairing : ∀ b P Q, Split S P Q t b →
    between P t (20001/40000) → energy P t ≤ 9*sigma P b/4 →
    sigma P b < 0.0001 →
    S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular

variable {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ} {regular : Prop}

/-- A star of mass exactly 24 has 24 sites, all at radius two, and the
    property `regular` that the pairing step provides. -/
theorem normalized (f : Feasible S t b) (size : S.card ≤ 78)
    (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (proj : ∀ P ⊆ S, between P t maxCap → Transverse P t)
    (cert : Cert S t regular) (hm : mass S b = 24) :
    S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular := by
  obtain ⟨P,Q,part,dis,cnt,ord⟩ := nearest b 24 S (many f hm)
  have h : Split S P Q t b := ⟨f, size, hm, part, dis, cnt, ord⟩
  have sub : P ⊆ S := fun i hi => h.inner i hi
  have symm := fun i hi j hj => sym i (h.inner i hi) j (h.inner j hj)
  have direct := cert.dispersion b f hm size
  have r₂ := cert.rows P Q part dis cnt h.rest
  have cost := h.second (h.low direct).le
  have top : between P t maxCap := h.ppCap (by unfold maxCap; linarith only [cost,h.low direct])
  have tr := proj P sub top
  obtain ⟨_,lin,sc⟩ := h.shortII symm tr direct r₂
  have bound : harm P t kernel ≤ 9*sigma P b/4 + 0.000407 :=
    (cert.upper P sub cnt (h.ppCap (by linarith only [sc]))).trans
      (by linarith only [h.angularUpper symm tr top])
  have small := bottom h (cert.exterior P Q part dis cnt) (cert.single P Q part dis cnt)
    bound lin sc
  exact cert.pairing b P Q h (h.ppCap (by linarith only [small]))
    (h.angularUpper symm tr top) small

/-- The cubic count: the mass is at most 24, and mass 24 gives the
    conclusion of `normalized`. A star of larger mass is first scaled to
    mass 24. -/
theorem cubic (f : Feasible S t b) (size : S.card ≤ 78)
    (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (proj : ∀ P ⊆ S, between P t maxCap → Transverse P t)
    (cert : Cert S t regular) :
    mass S b ≤ 24 ∧ (mass S b = 24 → S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular) := by
  rcases lt_or_ge (mass S b) 24 with h|h
  · exact ⟨h.le,fun e => (h.ne e).elim⟩
  obtain ⟨z,p,u,e⟩ := scaleCube _ h
  obtain ⟨g,m⟩ := rescale f z p u
  obtain ⟨ct,all,r⟩ := normalized g size sym proj cert (m.trans e)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [ct]; norm_num)
  have top : 1 ≤ z := calc
    1 = z*b i := (all i hi).symm
    _ ≤ z := mul_le_of_le_one_right p.le (f.top i hi)
  have fixed := u.antisymm top
  subst z
  simp only [one_mul, one_pow] at all e
  exact ⟨e.le,fun _ => ⟨ct,all,r⟩⟩

omit [DecidableEq ι] in
/-- Conversely, 24 sites with all inward fractions one have mass 24. -/
theorem converse (size : S.card = 24) (atOne : ∀ i ∈ S, b i = 1) :
    mass S b = 24 := by
  have h : mass S b = ∑ _i ∈ S, (1:ℝ) :=
    sum_congr rfl (fun i hi => by simp [atOne i hi])
  rw [h, sum_const, size]
  norm_num

/-- Mass 24 holds exactly when the conclusion of `normalized` holds. -/
theorem iff_regular (f : Feasible S t b) (size : S.card ≤ 78)
    (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (proj : ∀ P ⊆ S, between P t maxCap → Transverse P t)
    (cert : Cert S t regular) :
    mass S b = 24 ↔ S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular :=
  ⟨(cubic f size sym proj cert).2, fun a => converse a.1 a.2.1⟩

#print axioms normalized
#print axioms cubic
#print axioms converse
#print axioms iff_regular
end Short
end D4
