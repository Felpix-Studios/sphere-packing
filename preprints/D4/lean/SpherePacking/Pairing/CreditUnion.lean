import CreditSum
import CountJoinForms

/-! # Pair and singleton contributions in the matching charge

The constant feature has been added to every singleton at weight 1/24.
Each singleton diagonal is shared by its 23 incident pairs. The mixed
orders have union of size two when the singleton belongs to the pair,
and union of size three otherwise. -/
noncomputable section
namespace D4.Pin.Charge
open Finset Forms

variable {ι : Type*} [DecidableEq ι] {P : Finset ι} {p : Forms.Grams ι}

def mix (p : Forms.Grams ι) (I : Finset ι) (e : ι) := p.K I {e} + p.K {e} I

def incident (p : Forms.Grams ι) (I : Finset ι) := ∑ e ∈ I, mix p I e

def separate (p : Forms.Grams ι) (T : Finset ι) :=
  ∑ I ∈ T.powersetCard 2, ∑ e ∈ T \ I, mix p I e

def singleton (p : Forms.Grams ι) (I : Finset ι) :=
  2 * (Forms.edge (spinFree p) I + Forms.diag (spinFree p) I)

def more (p : Forms.Grams ι) (I : Finset ι) := incident p I + singleton p I

def augmented (p : Forms.Grams ι) (price face : Finset ι → ℝ) : Angular.Pure ι where
  K₂ I := Forms.overlap (fun _ => 1) p.K I + more p I
  K₃ T := Forms.overlap (fun _ => 1) p.K T + separate p T
  K₄ := Forms.overlap (fun _ => 1) p.K
  F := pureF p
  price := price
  face := face

lemma mix_total (p : Forms.Grams ι) (P : Finset ι) :
    (∑ I ∈ P.powersetCard 2, incident p I) + (∑ T ∈ P.powersetCard 3, separate p T) =
      ∑ e ∈ P, spinCross P p e := by
  unfold separate spinCross
  rw [Incidence.links P 2 (fun T I => ∑ e ∈ T \ I, mix p I e),
    ← sum_add_distrib,sum_comm (s := P)]
  refine sum_congr rfl fun I hI => ?_
  have he (j) (hj : j ∈ P \ I) : insert j I \ I = {j} := by
    ext k
    have hn := (mem_sdiff.mp hj).2
    simp only [mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun a => a.1.resolve_right a.2,fun h => ⟨Or.inl h,h ▸ hn⟩⟩
  have h1 : (∑ j ∈ P \ I, ∑ e ∈ insert j I \ I, mix p I e) =
      ∑ j ∈ P \ I, mix p I j :=
    sum_congr rfl fun j hj => by rw [he j hj,sum_singleton]
  rw [h1,add_comm]
  exact sum_sdiff (mem_powersetCard.mp hI).1

lemma singleton_total (p : Forms.Grams ι) (n : P.card = 24) :
    (∑ I ∈ P.powersetCard 2, singleton p I) = quad P (fun _ => 1) (spinFree p) := by
  have he := quadSplit P (fun _ => 1) (spinFree p)
  simp only [singleton,← mul_sum,sum_add_distrib,ones,diagSum n,one_pow,one_mul] at he ⊢
  linarith

structure Valid (P : Finset ι) (p : Forms.Grams ι) : Prop where
  pair : Zonal.PSD (P.powersetCard 2 ∪ P.powersetCard 1) p.K
  pivot : ∀ i ∈ P, Zonal.PSD (P.erase i) (p.H i)
  free : Zonal.PSD P p.G

theorem Valid.positive (h : Valid P p) (n : P.card = 24) (price face : Finset ι → ℝ) :
    0 ≤ Angular.pureSum P (augmented p price face) := by
  have h1 := spinPositive (p := p) (fun _ => 1) h.pair
  have h2 := pivotPositive (fun _ _ => zero_le_one) h.pivot
  have h3 : 0 ≤ quad P (fun _ => 1) p.G := h.free _
  have h4 := pairSum P (fun _ => 1) p.K
  simp only [prod_const_one,ones] at h4
  have h5 := mix_total p P
  have h6 := singleton_total p n
  simp only [spinValue,quad,one_mul] at h1 h3 h4 h6
  simp only [Angular.pureSum,augmented,more,sum_add_distrib,pureFSum n,quad,one_mul]
  linarith only [h1,h2,h3,h4,h5,h6]

#print axioms Valid.positive
end D4.Pin.Charge
