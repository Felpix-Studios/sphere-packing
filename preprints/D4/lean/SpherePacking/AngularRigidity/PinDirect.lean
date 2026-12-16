import PinHull
import CountBase
import CountCosts
import PriceII
import PhysicalStar

/-!
# Local equality follows from matching and the tangent inequality

The assignment need only have squared error at most 187/1000. The remaining
two inputs are the assignment of 24 directions and the tangent inequality
on the fixed D4 contact shell. All omitted neighbours are charged at once.
Paper: pairing and rigidity near the regular 24-cell, `pair:statement`.
-/

noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} {P S Q : Finset ι} {u v : ι → E} {b : ι → ℝ}

def regular (S : Finset ι) (u : ι → E) : Prop :=
  ∃ F : Frame, ∀ z : E, ‖z‖ = 2 →
    ((∃ i ∈ S, (2:ℝ) • u i = F z) ↔ z ∈ scaledD4)

def Matched (P : Finset ι) (u : ι → E) : Prop :=
  ∃ (G : Frame) (v : ι → E), Reference P v ∧ error P (G ∘ u) v ≤ 0.187

def TangentLaw (ι : Type*) : Prop :=
  ∀ (P : Finset ι) (v : ι → E), P.card = 24 → Reference P v → Tangent P v

lemma rotate_dots (F : Frame) (u : ι → E) : dots (F ∘ u) = dots u := by
  funext i j
  exact F.inner_map_map (u i) (u j)

lemma regular_from {F : Frame} (hv : Reference P v)
    (h : ∀ i ∈ P, F (u i) = v i) : regular P u := by
  refine ⟨F.symm,fun z hz => ?_⟩
  rw [← hv.shell z hz]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [← h i hi, ← map_smul]
  exact (F.eq_symm_apply).symm.symm

variable [DecidableEq ι]

lemma radial_loss (h : Split S P Q (dots u) b) : sigma P b ≤ loss P b := by
  refine sum_le_sum fun i hi => ?_
  have hb := h.top i (h.inner i hi)
  have hp := h.pos i (h.inner i hi)
  have hb2 := pow_le_pow_left₀ hp.le hb 2
  have hl : b i ^ 3 ≤ b i := by nlinarith [mul_le_mul_of_nonneg_left hb2 hp.le]
  unfold rad
  nlinarith [mul_nonneg (show 0 ≤ 3-R by linarith [radHigh]) (sub_nonneg.mpr hb)]

lemma exterior_loss (h : Split S P Q (dots u) b)
    (hQ : ∀ j ∈ Q, b j ≤ 52 * sigma P b) :
    loss P b ≤ 54 * (52 * sigma P b) ^ 3 := by
  rw [← h.balance,mass]
  have hm := sum_le_sum (s := Q)
    (fun j hj => pow_le_pow_left₀ (h.pos j (h.outer j hj)).le (hQ j hj) 3)
  rw [sum_const,nsmul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.rest)
    (pow_nonneg (mul_nonneg (by norm_num) h.sigmaPos) _))

lemma exact_loss (h : Split S P Q (dots u) b) (hs : sigma P b < 0.0001)
    (hQ : ∀ j ∈ Q, b j ≤ 52 * sigma P b) :
    sigma P b = 0 ∧ S = P ∧ ∀ i ∈ P, b i = 1 := by
  have hl := (radial_loss h).trans (exterior_loss h hQ)
  have h0 := h.sigmaPos
  have he : sigma P b = 0 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hs.le 2) h0
    linarith
  have hq : Q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    linarith [hQ j hj,h.pos j (h.outer j hj)]
  refine ⟨he,by simpa [hq] using h.part.symm, ?_⟩
  intro i hi
  have hr := h.oneRadius i hi
  have hu := h.top i (h.inner i hi)
  unfold rad at hr
  nlinarith [mul_nonneg (show 0 ≤ R-2.8 by linarith [radLow]) (sub_nonneg.mpr hu)]

theorem pinned (h : Split S P Q (dots u) b) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hv : Reference P v) (hp : Tangent P v) (hs : sigma P b < 0.0001)
    (hBest : best P u v) (he : error P u v ≤ 0.187) :
    S = P ∧ (∀ i ∈ P, b i = 1) ∧ ∀ i ∈ P, u i = v i := by
  have hb := aligned_error h (fun i hi => hu i (h.inner i hi)) hv.unit hp hBest he hs
  have hQ := exterior_inward h hu hv hb
  obtain ⟨h0,hp',hc⟩ := exact_loss h hs hQ
  refine ⟨hp',hc,?_⟩
  intro i hi
  have hd : ‖u i - v i‖ ^ 2 ≤ error P u v :=
    single_le_sum (fun j _ => sq_nonneg ‖u j - v j‖) hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem direct (h : Split S P Q (dots u) b) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hp : TangentLaw ι) (hm : Matched P u) (hs : sigma P b < 0.0001) :
    S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular S u := by
  obtain ⟨G,v,hv,he⟩ := hm
  obtain ⟨H,hH,hm⟩ := best_exists P (G ∘ u) v
  let F := G.trans H
  have he' : error P (F ∘ u) v ≤ 0.187 := hH.trans he
  have h' : Split S P Q (dots (F ∘ u)) b := by rw [rotate_dots]; exact h
  have hu' : ∀ i ∈ S, ‖(F ∘ u) i‖ = 1 := fun i hi => (F.norm_map _).trans (hu i hi)
  obtain ⟨hP,hb,hf⟩ := pinned h' hu' hv (hp P v h.size hv) hs hm he'
  rw [hP]
  exact ⟨h.size,hb,regular_from (F := F) hv hf⟩

def MatchLaw (S : Finset ι) (u : ι → E) : Prop :=
  ∀ b P Q, Split S P Q (dots u) b →
    between P (dots u) (20001/40000) → energy P (dots u) ≤ 9*sigma P b/4 →
    sigma P b < 0.0001 → Matched P u

theorem smallPairing (hu : ∀ i ∈ S, ‖u i‖ = 1) (hp : TangentLaw ι) (hm : MatchLaw S u) :
    Short.SmallPairing S (dots u) (regular S u) := by
  intro b P Q h hc he hs
  exact direct h hu hp (hm b P Q h hc he hs) hs

#print axioms exact_loss
#print axioms direct

end D4.Pin
