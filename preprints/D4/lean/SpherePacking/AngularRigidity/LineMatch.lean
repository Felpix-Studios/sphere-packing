import LineShell
import LineEndpoints

/-! # From ordered matching credit to an exact regular shell
Paper: pairing and rigidity near the regular 24-cell, `pair:statement`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L P S Q : Finset ι} {u z : ι → E} {b : ι → ℝ}

lemma injective_labels (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hc : between P (dots u) (20001/40000)) {F : Frame}
    (he : error P (F ∘ u) z < 0.187) :
    Set.InjOn (fun i => (2:ℝ) • z i) (P : Set ι) := by
  have h1 (i) (hi : i ∈ P) : ‖F (u i) - z i‖ < 0.44 := by
    have hb := (single_le_sum (s := P)
      (fun j _ => sq_nonneg ‖F (u j)-z j‖) hi).trans_lt he
    nlinarith
  intro i hi j hj hij
  by_contra hn
  have h2 : z i = z j := smul_right_injective E (by norm_num : (2:ℝ)≠0) hij
  have ht := norm_sub_le (F (u i) - z i) (F (u j) - z j)
  rw [h2,sub_sub_sub_cancel_right,← map_sub,F.norm_map] at ht
  have hu1 := h1 i hi
  rw [h2] at hu1
  have hd := norm_sub_sq_real (u i) (u j)
  rw [hu i hi,hu j hj] at hd
  have hcap := hc i hi j hj hn
  unfold dots at hcap
  nlinarith only [hcap,hd,ht,hu1,h1 j hj,norm_nonneg (u i-u j)]

lemma reference_all (hz : ∀ i ∈ P, short ((2:ℝ) • z i))
    (hp : P.card = 24) (hinj : Set.InjOn (fun i => (2:ℝ) • z i) (P : Set ι)) :
    Reference P (pair ∘ z) := by
  classical
  have he : P.image (fun i => (2:ℝ) • z i) = labels := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i hi => labels_complete (hz i hi)
    rw [card_image_of_injOn hinj,hp]
    exact labels_size
  refine ⟨fun i hi => (pair.norm_map (z i)).trans (short_unit (hz i hi)),?_⟩
  intro y hy
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [Function.comp_apply,← map_smul]
    exact common_scaled (hz i hi).1
  intro hs
  have hl := labels_complete (x := pair y) ⟨scaled_common hs,(pair.norm_map _).trans hy⟩
  rw [← he] at hl
  obtain ⟨i,hi,hz'⟩ := mem_image.mp hl
  refine ⟨i,hi,?_⟩
  rw [Function.comp_apply,← map_smul,hz',pair_pair]

theorem matched_of_credit (hs : Split S P Q (dots u) b)
    (hu : ∀ i ∈ P, ‖u i‖ = 1) (hc : between P (dots u) (20001/40000))
    (hl : sigma P b < 0.0001) (hcredit : 22 < totalCredit P u) :
    Matched P u := by
  obtain ⟨L,f,hp⟩ := extract_pairs hu hc hs.size hcredit
  obtain ⟨v,m,a,d,h,hv⟩ := hp.lines hu hs hl
  obtain ⟨F,z,hz,he⟩ := hp.rounded h hv
  have hr := reference_all hz hs.size (injective_labels hu hc he)
  refine ⟨F.trans pair,pair ∘ z,hr,?_⟩
  have h1 : error P ((F.trans pair) ∘ u) (pair ∘ z) = error P (F ∘ u) z := by
    refine sum_congr rfl fun i _ => ?_
    change ‖pair (F (u i))-pair (z i)‖^2 = _
    rw [← map_sub,pair.norm_map]
    rfl
  exact h1.trans_le he.le

def CreditLaw (S : Finset ι) (u : ι → E) : Prop :=
  ∀ P ⊆ S, P.card = 24 → between P (dots u) (20001/40000) →
    energy P (dots u) < 9/40000 → 22 < totalCredit P u

theorem from_credit (hu : ∀ i ∈ S, ‖u i‖ = 1) (hc : CreditLaw S u) :
    Short.SmallPairing S (dots u) (regular S u) := by
  apply smallPairing hu (Finite.tangent_law ι)
  intro b P Q hs ht he hl
  have hsub : P ⊆ S := fun i hi => hs.inner i hi
  exact matched_of_credit hs (fun i hi => hu i (hsub hi)) ht hl
    (hc P hsub hs.size ht (by linarith))

#print axioms matched_of_credit
end D4.Pin
