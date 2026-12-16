import CreditUnion
import CountPureSigns

/-! # Scalar diagonal and disjoint singleton charges -/
noncomputable section
namespace D4.Pin.Charge
open Finset Forms Tuple

def extraTwo (r : Profile) (x : ℝ) :=
  Kernel.cross r.L r.T x 1 x + Kernel.cross r.L r.T x x 1 +
    2*(Kernel.self r.L r.T x + Kernel.self r.L r.T 1/23)

def extraThree (r : Profile) (x y z : ℝ) :=
  Kernel.cross r.L r.T x y z + Kernel.cross r.L r.T y x z + Kernel.cross r.L r.T z x y

def signed (r : Profile) (f : Face) (x y z : ℝ) :=
  r.expr f x y z + extraTwo r x + extraTwo r y + extraTwo r z + 22*extraThree r x y z

def Third (r : Profile) (f : Face) : Prop :=
  ∀ x y z, Block.triangle r.c r.c x y z → signed r f x y z ≤ fee3

variable {ι : Type*} [DecidableEq ι] [Nonempty ι] {P : Finset ι} {i j k : ι}
    {t : ι → ι → ℝ} {p : Forms.Grams ι} {r : Profile} {f : Face}

lemma price_two (g : Uses r P t p) (phys : Physical.Realized P t)
    (hi : i ∈ P) (hj : j ∈ P) (ij : i ≠ j) :
    more p {i,j} = extraTwo r (t i j) := by
  rw [more,incident,sum_insert (by simp [ij]),sum_singleton,singleton,Forms.diag,
    edgeEq _ ij,edgeEq _ ij]
  simp only [mix,spinFree,g.kernel,
    Kernel.twoOrders r.valid r.pass phys hi hj hi ij,Kernel.twoOrders r.valid r.pass phys hi hj hj ij,
    Kernel.sites r.valid r.pass phys hi hj,Kernel.sites r.valid r.pass phys hj hi,
    Kernel.sites r.valid r.pass phys hi hi,Kernel.sites r.valid r.pass phys hj hj,
    phys.diagonal hi,phys.diagonal hj,phys.swap j i,extraTwo]
  ring

lemma price_three (g : Uses r P t p) (phys : Physical.Realized P t)
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    separate p {i,j,k} = extraThree r (t i j) (t i k) (t j k) := by
  have e1 : ({i,j,k} : Finset ι) \ {i,j} = {k} := by
    ext x; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  have e2 : ({i,j,k} : Finset ι) \ {i,k} = {j} := by
    ext x; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  have e3 : ({i,j,k} : Finset ι) \ {j,k} = {i} := by
    ext x; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  rw [separate,threeSum ij ik jk]
  simp only [e1,e2,e3,sum_singleton,mix,g.kernel,
    Kernel.twoOrders r.valid r.pass phys hi hj hk ij,
    Kernel.twoOrders r.valid r.pass phys hi hk hj ik,
    Kernel.twoOrders r.valid r.pass phys hj hk hi jk,
    phys.swap k i,phys.swap k j,phys.swap j i,extraThree]

theorem augmentedSigns (g : Uses r P t p) (phys : Physical.Realized P t)
    (cap : between P t r.c) (tri : Third r f) (four : Fourth r.L r.T r.c f fee4) :
    Angular.Signs P (augmented p (price r.pay t) (faces f t)) fee3 fee4 where
  triple T ht := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp size
    have hi := sub (show i ∈ ({i,j,k} : Finset ι) by simp)
    have hj := sub (show j ∈ ({i,j,k} : Finset ι) by simp)
    have hk := sub (show k ∈ ({i,j,k} : Finset ι) by simp)
    have he := tri _ _ _ (legal₃ phys cap hi hj hk ij ik jk)
    unfold signed Profile.expr at he
    simp only [augmented,pureF,threeSum ij ik jk,faces_eq f phys ij ik jk,
      price_two g phys hi hj ij,price_two g phys hi hk ik,price_two g phys hj hk jk,
      price_three g phys hi hj hk ij ik jk]
    linarith only [he,g.line phys hi hj ij,g.line phys hi hk ik,g.line phys hj hk jk,
      g.center phys hi hj hk ij ik jk]
  quartet U hu := by
    simp only [augmented,g.kernel]
    exact four.bound r.valid r.pass phys cap _ hu

#print axioms price_two
#print axioms price_three
#print axioms augmentedSigns
end D4.Pin.Charge
