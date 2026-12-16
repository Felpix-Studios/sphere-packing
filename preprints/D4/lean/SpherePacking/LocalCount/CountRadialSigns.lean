import CountFaces
import CountBanks
import CountPackedMass
import SpinPayload

/-! The radial rows use the same face payment as the angular quartet.
    Their labelled interpolation is applied only after the angular and
    physical radius checks. -/
noncomputable section
namespace D4.MassData
open Finset D4.Tuple Spin.Sparse

structure Bid where
  v₀ : ℝ → ℝ
  v₁ : ℝ → ℝ
  v₂ : ℝ → ℝ

def Bid.price (m : Bid) (t : ℝ) : Bool → Bool → ℝ
  | false,false => m.v₀ t
  | true,false | false,true => m.v₁ t
  | true,true => m.v₂ t

def Bid.pay (m : Bid) (t b e : ℝ) := Bits.rect (b^3) (e^3) (m.price t)

lemma Bid.symm (m : Bid) (t b e : ℝ) : m.pay t b e = m.pay t e b := by
  simp [pay,Bits.rect,Bits.avg,price]
  ring

lemma freeSymm (t b e : ℝ) : free t b e = free t e b := by
  unfold free
  refine sum_congr rfl fun k _ => ?_
  congr 1
  exact Block.symmetric 7 (block k) (bern b) (bern e)

def H := Block.full pivot₀ pivot₁

lemma Hsymm (w z v x y t : ℝ) : H w z v x y t = H w v z y x t := by
  have swap (m : Block.Bank) :
      Bits.rect z v (fun i j => Block.transverse Block.double m (3/4) (3/4) i j x y t) =
      Bits.rect v z (fun i j => Block.transverse Block.double m (3/4) (3/4) i j y x t) := by
    rw [Block.mixTerms,Block.mixTerms]
    refine sum_congr rfl fun k _ => ?_
    rw [Block.symmetric,Physical.angularKernel,Physical.angularKernel,mul_comm x y,
      mul_comm (1-x^2) (1-y^2)]
  simp only [H,Block.full,Bits.box,Bits.avg,Bool.false_eq_true,if_false,if_true,swap]

def massBank := Kernel.SpinMass.bank

lemma hEq : Block.full pivot₀ pivot₁ = H := rfl

def Bid.line (m : Bid) (t b e : ℝ) :=
  b^3*e^3*Kernel.diag massBank table14 t +
    (e^3*H (b^3) (e^3) (e^3) t t 1 + b^3*H (e^3) (b^3) (b^3) t t 1)/2 +
    free t b e + (allowance b + allowance e) - (24-(b^3+e^3))*m.pay t b e/22

def Bid.Pair (m : Bid) : Prop :=
  ∀ t b e, -1 ≤ t → t ≤ 3/4 → 0 ≤ b → b ≤ 1 → 0 ≤ e → e ≤ 1 →
    0 ≤ Tilt.gap b e t → m.line t b e ≤ Costs.m2

def Bid.anchor (m : Bid) (x y z : ℝ) (s : Bool → ℝ) : Bits.Pivot where
  overlap := Kernel.common massBank table14 x y z
  leg i j k := Block.transverse Block.double (if i then pivot₁ else pivot₀) (3/4) (3/4) j k x y z
  price := m.price z
  square := s
  t := z

def Bid.Triple (m : Bid) (f : Face) : Prop :=
  ∀ x y z, Block.triangle (3/4) (3/4) x y z →
    ∃ a b c : Bool → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
      ∀ i j k, Bits.raw (m.anchor x y z a) (m.anchor z x y b) (m.anchor y z x c)
        (mean f x y z) i j k ≤ Costs.m4

structure Bid.Check (m : Bid) (f : Face) : Prop where
  pair : m.Pair
  triple : m.Triple f
  fourth : Fourth massBank table14 (3/4) f Costs.m6

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {t : ι → ι → ℝ}
  {b : ι → ℝ} {m : Bid} {f : Face} {i j k : ι}

def Bid.prices (m : Bid) (f : Face) (t : ι → ι → ℝ) (b : ι → ℝ) : Forms.Prices ι where
  allowance i := allowance (b i)
  price := Forms.edge (fun i j => m.pay (t i j) (b i) (b j))
  face := faces f t
  γ := γ

lemma Bid.prices_eq (m : Bid) (f : Face) (b : ι → ℝ)
    (phys : Physical.Realized S t) (ij : i ≠ j) :
    (m.prices f t b).price {i,j} = m.pay (t i j) (b i) (b j) := by
  simp only [prices,Forms.edgeEq _ ij,phys.swap j i,m.symm (t i j) (b j) (b i)]
  ring

lemma Bid.expect (m : Bid) (x y z p q r : ℝ) (a : Bool → ℝ) :
    Bits.expected (m.anchor x y z a) (p^3) (q^3) (r^3) =
    22*(p^3*Kernel.common massBank table14 x y z + H (p^3) (q^3) (r^3) x y z) +
      m.pay z q r := rfl

variable [Nonempty ι]

def actual (t : ι → ι → ℝ) (b : ι → ℝ) :=
  forms t b (Kernel.canonical massBank table14 t)

lemma Bid.Pair.bound (row : m.Pair) (f : Face) (phys : Physical.Realized S t)
    (h : Feasible S t b) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) :
    let w := fun i => (b i)^3
    let d := Forms.full (actual t b) w (m.prices f t b)
    d.g₂ {i,j} + (∑ k ∈ ({i,j}:Finset ι), d.A k) ≤
      (FullSupport.free w {i,j} * d.price {i,j})/22 + Costs.m2 := by
  have cap := Short.globalCap h i hi j hj ij
  have u := row _ _ _ (phys.floor hi hj) cap (h.pos i hi).le (h.top i hi)
    (h.pos j hj).le (h.top j hj)
    (Tilt.gapNonneg (h.pos i hi).le (h.top i hi) (h.pos j hj).le (h.top j hj)
      (h.sep i hi j hj ij) (cap.trans (by norm_num)))
  simp only [Forms.full,actual,forms,Forms.overlap₂ _ _ ij,Forms.leg,Forms.edgeEq _ ij,
    Kernel.diagonal (show Kernel.valid massBank from Kernel.SpinMass.checked) pass14 phys hi hj ij,
    FullSupport.free,sum_insert (show i ∉ ({j}:Finset ι) by simp [ij]),sum_singleton,
    phys.diagonal hi,phys.diagonal hj,phys.swap j i,freeSymm (t i j) (b j) (b i),
    m.prices_eq f b phys ij]
  simp only [prices,hEq]
  unfold line at u
  linarith only [u]

lemma Bid.Triple.bound (row : m.Triple f) (phys : Physical.Realized S t)
    (h : Feasible S t b) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let w := fun i => (b i)^3
    let d := Forms.full (actual t b) w (m.prices f t b)
    d.g₃ {i,j,k} + FullSupport.free w {i,j,k}*d.face {i,j,k} +
      (∑ I ∈ ({i,j,k}:Finset ι).powersetCard 2, d.price I)/22 ≤ Costs.m4/22 := by
  obtain ⟨a,b',c,pa,pb,pc,raw⟩ := row _ _ _ (legal₃ phys (Short.globalCap h) hi hj hk ij ik jk)
  have u := Bits.transfer (h.pos i hi).le (h.top i hi) (h.pos j hj).le (h.top j hj)
    (h.pos k hk).le (h.top k hk)
    ⟨phys.floor hj hk,h.sep j hj k hk jk,pa⟩
    ⟨phys.floor hi hk,by rw [capSymm]; exact h.sep i hi k hk ik,pb⟩
    ⟨phys.floor hi hj,h.sep i hi j hj ij,pc⟩ raw
  rw [m.expect,m.expect,m.expect,m.symm (t i k) (b k) (b i)] at u
  simp only [Forms.full,actual,forms,Forms.threeSum ij ik jk,Forms.threeOff _ ij ik jk,
    Kernel.triple _ (show Kernel.valid massBank from Kernel.SpinMass.checked) pass14 phys hi hj hk ij ik jk,
    FullSupport.free,sum_insert (show i ∉ ({j,k}:Finset ι) by simp [ij,ik]),
    sum_insert (show j ∉ ({k}:Finset ι) by simp [jk]),sum_singleton,
    phys.swap k i,phys.swap k j,phys.swap j i,m.prices_eq f b phys ij,
    m.prices_eq f b phys ik,m.prices_eq f b phys jk]
  simp only [prices,faces_eq f phys ij ik jk,hEq,Hsymm _ _ _ (t i k) (t i j),
    Hsymm _ _ _ (t i j) (t j k),Hsymm _ _ _ (t j k) (t i k)]
  linarith only [u]

theorem Bid.Check.cert (row : m.Check f) (phys : Physical.Realized S t)
    (h : Feasible S t b) :
    ∃ p r, Forms.Good S p ∧ Forms.FullSigns S (fun i => b i ^ 3)
      (Forms.full p (fun i => b i ^ 3) r) := by
  have g : Kernel.valid massBank := Kernel.SpinMass.checked
  refine ⟨actual t b,m.prices f t b,good phys h (Kernel.canonical_pairs g pass14 phys),?_⟩
  constructor
  · change 0 ≤ γ
    norm_num [γ]
  · intro i hi
    simp only [Forms.full,actual,forms,prices,phys.diagonal hi]
    exact exactSingleton (h.pos i hi).le (h.top i hi)
  · intro I hI
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hI
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp size
    exact row.pair.bound f phys h (sub (by simp)) (sub (by simp)) ij
  · intro I hI
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hI
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp size
    exact row.triple.bound phys h (sub (by simp)) (sub (by simp)) (sub (by simp)) ij ik jk
  · intro U hu
    exact sub_le_iff_le_add'.mp (row.fourth.bound g pass14 phys
      (Short.globalCap h) (fun i => b i ^ 3) hu)

#print axioms Bid.Check.cert
#print axioms Bid.Pair.bound
#print axioms Bid.Triple.bound
end D4.MassData
