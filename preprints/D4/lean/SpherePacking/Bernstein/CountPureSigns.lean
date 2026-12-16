import CountFaces
import CountBanks

/-! Reduction of both pure marked rows and the unmarked upper row to
    their actual three- and four-angle inequalities. -/
noncomputable section
namespace D4.Tuple
open Finset

structure Profile where
  L : Kernel.Bank
  T : Spin.Table
  c : ℝ
  H : Face
  G : ℝ → ℝ
  pay : ℝ → ℝ
  valid : Kernel.valid L
  pass : Spin.Table.Pass T 14
  symm : ∀ x y t, H x y t = H y x t

def Profile.line (r : Profile) (x : ℝ) :=
  Kernel.diag r.L r.T x + r.pay x + r.H x x 1 + r.G x + r.G 1/23

def Profile.center (r : Profile) (x y z : ℝ) :=
  Kernel.common r.L r.T x y z + r.H x y z

def Profile.expr (r : Profile) (f : Face) (x y z : ℝ) :=
  22*(r.center x y z + r.center z x y + r.center y z x) +
    r.line x + r.line y + r.line z + 462*mean f x y z

def Profile.Third (r : Profile) (f : Face) (ceiling : ℝ) : Prop :=
  ∀ x y z, Block.triangle r.c r.c x y z → r.expr f x y z ≤ ceiling

variable {ι : Type*} [DecidableEq ι] [Nonempty ι] {S : Finset ι}
  {t : ι → ι → ℝ} {i j k : ι} {p : Forms.Grams ι} {r : Profile}
  {f : Face} {ceiling fee : ℝ}

structure Uses (r : Profile) (S : Finset ι) (t : ι → ι → ℝ) (p : Forms.Grams ι) : Prop where
  kernel : p.K = Kernel.canonical r.L r.T t
  pivot : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, p.H i j k = r.H (t i j) (t i k) (t j k)
  global : ∀ i ∈ S, ∀ j ∈ S, p.G i j = r.G (t i j)

theorem Uses.line (g : Uses r S t p) (phys : Physical.Realized S t)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) :
    Forms.overlap (fun _ => 1) p.K {i,j} + price r.pay t {i,j} +
      Forms.correction p {i,j} = r.line (t i j) := by
  rw [Forms.overlap₂ _ _ ij,price_eq r.pay phys ij,g.kernel,
    Kernel.diagonal r.valid r.pass phys hi hj ij]
  simp only [Forms.correction,Forms.leg,Forms.diag,Forms.edgeEq _ ij,
    g.pivot i hi j hj j hj,g.pivot j hj i hi i hi,g.global i hi j hj,g.global j hj i hi,
    g.global i hi i hi,g.global j hj j hj,phys.diagonal hi,phys.diagonal hj,
    phys.swap j i,Profile.line]
  ring

theorem Uses.center (g : Uses r S t p) (phys : Physical.Realized S t)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Forms.overlap (fun _ => 1) p.K {i,j,k} + Forms.off p.H {i,j,k} =
    r.center (t i j) (t i k) (t j k) + r.center (t j k) (t i j) (t i k) +
      r.center (t i k) (t j k) (t i j) := by
  rw [g.kernel,Kernel.triple _ r.valid r.pass phys hi hj hk ij ik jk,Forms.threeOff _ ij ik jk]
  simp only [g.pivot i hi j hj k hk,g.pivot i hi k hk j hj,g.pivot j hj i hi k hk,
    g.pivot j hj k hk i hi,g.pivot k hk i hi j hj,g.pivot k hk j hj i hi,
    phys.swap j i,phys.swap k i,phys.swap k j,r.symm (t i k) (t i j),
    r.symm (t i j) (t j k),r.symm (t j k) (t i k),Profile.center]
  ring

theorem Uses.angular (g : Uses r S t p) (phys : Physical.Realized S t)
    (cap : between S t r.c) (triple : r.Third f ceiling) (quartet : Fourth r.L r.T r.c f fee) :
    Angular.Signs S (Forms.pureGrams p (price r.pay t) (faces f t)) ceiling fee where
  triple U hu := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hu
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp size
    have hi := sub (show i ∈ ({i,j,k}:Finset ι) by simp)
    have hj := sub (show j ∈ ({i,j,k}:Finset ι) by simp)
    have hk := sub (show k ∈ ({i,j,k}:Finset ι) by simp)
    have bound := triple _ _ _ (legal₃ phys cap hi hj hk ij ik jk)
    unfold Profile.expr at bound
    simp only [Forms.pureGrams,Forms.pureF,Forms.threeSum ij ik jk,faces_eq f phys ij ik jk]
    linarith only [bound,g.line phys hi hj ij,g.line phys hi hk ik,g.line phys hj hk jk,
      g.center phys hi hj hk ij ik jk]
  quartet U hu := by
    simp only [Forms.pureGrams,g.kernel]
    exact quartet.bound r.valid r.pass phys cap _ hu

def upperProfile (L : Kernel.Bank) (T : Spin.Table) (pay : ℝ → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14) : Profile where
  L := L
  T := T
  c := 0.503
  H := Block.transverse Block.single EdgeU.pivot 0.503 0.503 false false
  G := EdgeU.harmonic
  pay := pay
  valid := h
  pass := pass
  symm := fun _ _ _ => Block.transverse_symm _ _ _ _ _ _ _ _ _

def markedProfile (u : Block.Draw) (L : Kernel.Bank) (T : Spin.Table) (pay : ℝ → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14) : Profile where
  L := L
  T := T
  c := u.c
  H := u.pivot false false
  G := Block.global u.free false false
  pay := pay
  valid := h
  pass := pass
  symm := u.pivotSymm false false

lemma upperUses (L : Kernel.Bank) (T : Spin.Table) (pay : ℝ → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14) :
    Uses (upperProfile L T pay h pass) S t (EdgeU.forms t (Kernel.canonical L T t)) :=
  ⟨rfl,by intros; rfl,by intros; rfl⟩

lemma markedUses {Q : Finset ι} (d : Disjoint S Q) (u : Block.Draw) (L : Kernel.Bank)
    (T : Spin.Table) (pay : ℝ → ℝ) (a : ι → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14) :
    Uses (markedProfile u L T pay h pass) S t
      (u.instantiate (Kernel.canonical L T t) Q t a).toGrams where
  kernel := rfl
  pivot i _ j hj k hk := by
    simp only [Block.Draw.instantiate,Block.innerLabel d hj,Block.innerLabel d hk,markedProfile]
  global i hi j hj := by
    simp only [Block.Draw.instantiate,Block.innerLabel d hi,Block.innerLabel d hj,markedProfile]

#print axioms Uses.line
#print axioms Uses.center
#print axioms Uses.angular
#print axioms upperUses
#print axioms markedUses
end D4.Tuple
