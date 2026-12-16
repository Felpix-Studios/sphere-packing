import CountPureSigns
import CountPackedII
import CountPackedU
import CountEdgeII
import CountEdgeU
import SpinPayload

/-! All angular and marked premises outside the pointwise triple and
    quartet signs are discharged here on actual Euclidean data. -/
noncomputable section
namespace D4.Tuple
open Finset Spin.Sparse
set_option maxHeartbeats 600000

structure Row where
  u : Block.Draw
  bank : Kernel.Bank
  valid : Kernel.valid bank
  v : ℝ → ℝ
  pay : ℝ → ℝ
  L : ℝ
  η : ℝ
  ζ : ℝ
  e₃ : ℝ
  e₄ : ℝ
  eA : ℝ
  eB : ℝ
  lower : ℝ
  positive : 0 ≤ η+eA ∧ 0 ≤ ζ+eB
  net : lower ≤ L-92*e₃-276*Marked.M*eA-12*(Marked.M^2-1)*eB
  pair : ∀ x, -1 ≤ x → x ≤ u.c →
    v x + (Marked.M*η + (Marked.M^2-1)*ζ/23 + L/276) ≤ pay x + max 0 (x-1/2)

def Row.profile (r : Row) := markedProfile r.u r.bank table14 r.pay r.valid pass14

structure Row.Check (r : Row) (f : Face) : Prop where
  third : r.profile.Third f r.e₃
  fourth : Fourth r.bank table14 r.u.c f r.e₄
  left : r.u.signA r.bank table14 r.v (r.η+r.eA)
  right : r.u.signB r.bank table14 (r.ζ+r.eB)

def second : Row where
  u := EdgeII.bank
  bank := Kernel.SpinII.bank
  valid := Kernel.SpinII.checked
  v := Short.PriceII.V
  pay := EdgeII.price
  L := EdgeII.L
  η := EdgeII.η
  ζ := EdgeII.ζ
  e₃ := EdgeII.e₃
  e₄ := Costs.feeII
  eA := EdgeII.eA
  eB := EdgeII.eB
  lower := Costs.netII
  positive := EdgeII.positive
  net := EdgeII.net
  pair x lo hi := by
    rcases le_total x (1/2) with a|a
    · exact (EdgeII.low lo a).trans (le_add_of_nonneg_right (le_max_left _ _))
    · exact (EdgeII.high a hi).trans (add_le_add_right (le_max_right _ _) _)

def upper := upperProfile Kernel.SpinU.bank table14 EdgeU.price Kernel.SpinU.checked pass14

structure UpperCheck (f : Face) : Prop where
  third : upper.Third f 0.0000000000008370
  fourth : Fourth upper.L table14 upper.c f 0.00000000004369

variable {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
  {t : ι → ι → ℝ} {f : Face} {r : Row}

def Row.prices (r : Row) (f : Face) (t : ι → ι → ℝ) : Forms.MarkPrices ι where
  price := price r.pay t
  face := faces f t
  V := price r.v t
  L := r.L
  η := r.η
  ζ := r.ζ
  e₂ := 0
  e₃ := r.e₃
  e₄ := r.e₄
  eA := r.eA
  eB := r.eB

lemma actualExcess {i j : ι} (ne : i ≠ j) :
    excess t i j = max 0 (t i j - 1/2) := by
  by_cases h : 1/2 < t i j
  · rw [excess,if_pos (And.intro ne h),max_eq_right (sub_nonneg.mpr h.le)]
  · rw [excess,if_neg (show ¬(i ≠ j ∧ 1/2 < t i j) from fun k => h k.2),
      max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

theorem Row.Check.cert [Nonempty ι] (row : r.Check f)
    (phys : Physical.Realized (P ∪ Q) t) (d : Disjoint P Q) :
    Forms.MarkCert P Q t r.u.c r.u.b₀ r.u.b₁ r.lower r.e₄ r.v := by
  intro a ok cp cq mix
  let K := Kernel.canonical r.bank table14 t
  let p := r.u.instantiate K Q t a
  have hm := markedUses (t:=t) d r.u r.bank table14 r.pay a r.valid pass14
  have pp := phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  refine ⟨p,r.prices f t,r.u.good phys (Kernel.canonical_mixed r.valid pass14 phys) ok,?_,?_,le_rfl⟩
  · refine ⟨hm.angular pp cp row.third row.fourth,?_,r.positive.1,r.positive.2,?_,?_,?_⟩
    · exact fun _ _ _ _ ij => price_eq r.v phys ij
    · intro i hi j hj ij
      change price r.v t {i,j} + (Marked.M*r.η + (Marked.M^2-1)*r.ζ/23 + r.L/276 - 0)
        ≤ price r.pay t {i,j} + excess t i j
      rw [price_eq _ phys ij,price_eq _ phys ij,sub_zero,actualExcess ij]
      exact r.pair _ (pp.floor hi hj) (cp _ hi _ hj ij)
    · exact fun _ hI _ he => r.u.mixedACert r.valid pass14 phys d ok cp mix row.left hI he
    · exact fun _ hi _ hJ => r.u.mixedBCert r.valid pass14 phys ok cq mix row.right hi hJ
  · change r.lower ≤ r.L-276*0-92*r.e₃-276*Marked.M*r.eA-12*(Marked.M^2-1)*r.eB
    rw [mul_zero,sub_zero]
    exact r.net

theorem UpperCheck.cert [Nonempty ι] (row : UpperCheck f) (phys : Physical.Realized P t)
    (cap : between P t 0.503) :
    ∃ p price face, Forms.Good P p ∧ Forms.UpperSigns P t (Forms.pureGrams p price face) := by
  have a := upperUses (S:=P) (t:=t) Kernel.SpinU.bank table14 EdgeU.price Kernel.SpinU.checked pass14
  refine ⟨_,_,_,EdgeU.good phys (Kernel.canonical_pairs Kernel.SpinU.checked pass14 phys),
    a.angular phys cap row.third row.fourth,?_⟩
  intro i hi j hj ij
  have z := EdgeU.pair (t:=t) ij (phys.floor hi hj) (cap _ hi _ hj ij)
  change 2*(Short.kernel (t i j)+Short.kernel 1/23) +
    (Angular.lower/276 - 0.000000000002072) ≤ price EdgeU.price t {i,j} + excess t i j
  rw [price_eq _ phys ij]
  unfold EdgeU.toll at z
  linarith only [z]

#print axioms second
#print axioms upper
#print axioms Row.Check.cert
#print axioms UpperCheck.cert
end D4.Tuple
