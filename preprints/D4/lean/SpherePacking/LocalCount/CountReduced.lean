import CountExterior
import CountInputs

/-! `Inputs.reduce` combines the three count certificates with pairing.
    `Reduced.cert` adds the exterior estimate (`Joint.exterior`) and the
    single-site estimate (`single`). With the site bound from `count78`,
    `reduced` then gives the cubic count and its equality criterion. -/
noncomputable section
namespace D4
namespace Short
open Finset

variable {ι : Type*} [DecidableEq ι]

structure Reduced (S : Finset ι) (t : ι → ι → ℝ) (regular : Prop) : Prop where
  dispersion : ∀ b, Feasible S t b → mass S b = 24 → S.card ≤ 78 →
    spread S b < 0.255
  rows : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → Q.card ≤ 54 →
    Row P Q t 0.514846 0.70741 0.59407 0.13559 (-0.155143)
  upper : ∀ P ⊆ S, P.card = 24 → between P t 0.503 →
    harm P t kernel ≤ energy P t + 0.000407
  pairing : ∀ b P Q, Split S P Q t b →
    between P t (20001/40000) → energy P t ≤ 9*sigma P b/4 →
    sigma P b < 0.0001 →
    S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular

variable {S : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ} {regular : Prop}

theorem Reduced.cert (a : Reduced S t regular)
    (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (diag : ∀ i ∈ S, t i i = 1) (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j)
    (pos : Positive S t) : Cert S t regular :=
  ⟨a.dispersion,a.rows,a.upper,fun _ _ => Joint.exterior pos sym diag lo,
    fun _ _ part dis n => single pos sym diag lo part dis n,a.pairing⟩

theorem reduced (f : Feasible S t b)
    (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (diag : ∀ i ∈ S, t i i = 1) (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j)
    (pos : Positive S t)
    (proj : ∀ P ⊆ S, between P t maxCap → Transverse P t)
    (a : Reduced S t regular) :
    mass S b ≤ 24 ∧ (mass S b = 24 ↔ S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular) := by
  have size := count78 f diag lo pos
  have cert := a.cert sym diag lo pos
  exact ⟨(cubic f size sym proj cert).1, iff_regular f size sym proj cert⟩

theorem Inputs.reduce (h : Inputs S t) (pair : SmallPairing S t regular)
    (diag : ∀ i ∈ S, t i i = 1) (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j)
    (pos : Positive S t) : Reduced S t regular where
  dispersion b f m c := FullSupport.dispersion f c m (h.full b f m c)
  rows P Q u dis pc qc := by
    have s := h.marked P Q u dis pc qc
    have incl : P ⊆ S := u ▸ subset_union_left
    have dg : ∀ i ∈ P, t i i = 1 := fun i hi => diag i (incl hi)
    have lb : ∀ i ∈ P, ∀ j ∈ P, -1 ≤ t i j := fun i hi j hj => lo i (incl hi) j (incl hj)
    exact Marked.row (s.rows Costs.gainII) (PriceII.floor (pos.sub incl) pc dg lb)
  upper P p n cp := by
    obtain ⟨_,a⟩ := h.upper P p n cp
    exact Angular.upper n (fun i hi => diag i (p hi)) a
  pairing := pair

#print axioms Reduced.cert
#print axioms reduced
#print axioms Inputs.reduce
end Short
end D4
