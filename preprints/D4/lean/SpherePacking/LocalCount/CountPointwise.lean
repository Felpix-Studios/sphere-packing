import CountRows
import CountRadialSigns
import CountInputs

/-! `Checks.four` turns the three certificates into sign conditions
    (`Forms.Four`) on a realized star. `Four.inputs` then gives the three
    estimates in the form required by `Short.Inputs`. -/
noncomputable section
namespace D4.Forms
open Finset
variable {ι : Type*} [DecidableEq ι] {P Q : Finset ι} {t : ι → ι → ℝ}

theorem MarkCert.payload {c b₀ b₁ lower fee : ℝ} {v : ℝ → ℝ}
    (h : MarkCert P Q t c b₀ b₁ lower fee v) (n : P.card = 24) (d : Disjoint P Q) :
    Marked.Payload P Q t c b₀ b₁ lower fee v := by
  intro a ok cp cq mix
  obtain ⟨p,m,g,r,l,f⟩ := h a ok cp cq mix
  exact ⟨marked p m a,toMarked n d (fun e he => (ok e he).1) g r,l,f⟩

structure Four (S : Finset ι) (t : ι → ι → ℝ) : Prop where
  dispersion : ∀ b, Feasible S t b → mass S b = 24 → S.card ≤ 78 →
    ∃ p m, Good S p ∧ FullSigns S (fun i => (b i)^3) (full p (fun i => (b i)^3) m)
  marked : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → Q.card ≤ 54 →
    MarkCert P Q t 0.514846 0.70741 0.59407 Costs.netII Costs.feeII Short.PriceII.V
  upper : ∀ P ⊆ S, P.card = 24 → between P t 0.503 →
    ∃ p price face, Good P p ∧ UpperSigns P t (pureGrams p price face)

theorem Four.inputs {S : Finset ι} (w : Four S t) : Short.Inputs S t where
  full b f m c := by
    obtain ⟨p,r,h,s⟩ := w.dispersion b f m c
    exact ⟨_,toSigns (fun i hi => pow_nonneg (f.pos i hi).le 3) h s⟩
  marked P Q u d pc qc := by
    exact (w.marked P Q u d pc qc).payload pc d
  upper P z n c := by
    obtain ⟨p,r,f,h,s⟩ := w.upper P z n c
    exact ⟨_,toUpper n h s⟩

#print axioms MarkCert.payload
#print axioms Four.inputs
end D4.Forms

namespace D4.Tuple
open Finset

structure Checks : Prop where
  mass : ∃ m f, MassData.Bid.Check m f
  rowII : ∃ f, second.Check f
  top : ∃ f, UpperCheck f

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {t : ι → ι → ℝ}

omit [DecidableEq ι] in
lemma hasSite (P : Finset ι) (n : P.card = 24) : Nonempty ι := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < P.card by omega)
  exact ⟨x⟩

theorem Checks.four (rows : Checks) (phys : Physical.Realized S t) : Forms.Four S t where
  dispersion b h m _ := by
    obtain ⟨_,_,row⟩ := rows.mass
    have : Nonempty ι := by
      by_contra e
      have z : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => e ⟨i⟩
      simp [z,D4.mass] at m
    exact row.cert phys h
  marked P Q u d pc _ := by
    obtain ⟨_,b⟩ := rows.rowII
    have := hasSite P pc
    have h : Physical.Realized (P ∪ Q) t := u.symm ▸ phys
    exact b.cert h d
  upper P sub n cap := by
    obtain ⟨_,a⟩ := rows.top
    have := hasSite P n
    exact a.cert (phys.sub sub) cap

theorem Checks.inputs (rows : Checks) (phys : Physical.Realized S t) : Short.Inputs S t :=
  (rows.four phys).inputs

#print axioms Checks.four
#print axioms Checks.inputs
end D4.Tuple
