import CountTuples

/-! An unordered face charge by exact averaging over the six labellings.
    The same function is used on every incidence of a given face. -/
noncomputable section
namespace D4
namespace Tuple
open Finset
variable {ι : Type*} [DecidableEq ι] {S : Finset ι}
  {t : ι → ι → ℝ} {i j k l : ι} {c : ℝ}

abbrev Face := ℝ → ℝ → ℝ → ℝ

def mean (f : Face) (x y z : ℝ) :=
  ((f x y z + f y x z)/2 + (f x z y + f z x y)/2 + (f y z x + f z y x)/2)/3

def faces (f : Face) (t : ι → ι → ℝ) (T : Finset ι) :=
  Forms.off (fun i j k => f (t i j) (t i k) (t j k)) T / 3

theorem faces_eq (f : Face) (h : Physical.Realized S t)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    faces f t {i,j,k} = mean f (t i j) (t i k) (t j k) := by
  simp only [faces,Forms.threeOff _ ij ik jk,h.swap k i,h.swap k j,h.swap j i,mean]

def price (f : ℝ → ℝ) (t : ι → ι → ℝ) := Forms.edge (fun i j => f (t i j))

lemma price_eq (f : ℝ → ℝ) (h : Physical.Realized S t) (ij : i ≠ j) :
    price f t {i,j} = f (t i j) := by
  rw [price,Forms.edgeEq _ ij,h.swap j i]
  ring

omit [DecidableEq ι] in
theorem legal₃ (h : Physical.Realized S t) (u : between S t c)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Block.triangle c c (t i j) (t i k) (t j k) :=
  ⟨h.floor hi hj,u _ hi _ hj ij,h.floor hi hk,u _ hi _ hk ik,
    h.floor hj hk,u _ hj _ hk jk,h.minor hi hj hk⟩

structure Shape (c x y z u v w : ℝ) : Prop where
  left : ∀ s ∈ [x,y,z,u,v,w], -1 ≤ s
  right : ∀ s ∈ [x,y,z,u,v,w], s ≤ c
  edges : ∀ n, 0 ≤ Physical.elementary ([x,y,z,u,v,w].map (Physical.capSlack c)) n
  minors : ∀ n, 0 ≤ Physical.elementary (Physical.minors x y z u v w) n
  det : 0 ≤ Physical.det₄ x y z u v w

omit [DecidableEq ι] in
theorem legal₄ (h : Physical.Realized S t) (cap : between S t c)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    Shape c (t i j) (t i k) (t i l) (t j k) (t j l) (t k l) where
  left := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro s (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact h.floor hi hj
    · exact h.floor hi hk
    · exact h.floor hi hl
    · exact h.floor hj hk
    · exact h.floor hj hl
    · exact h.floor hk hl
  right := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro s (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact cap _ hi _ hj ij
    · exact cap _ hi _ hk ik
    · exact cap _ hi _ hl il
    · exact cap _ hj _ hk jk
    · exact cap _ hj _ hl jl
    · exact cap _ hk _ hl kl
  edges := h.edges_nonneg hi hj hk hl (cap _ hi _ hj ij) (cap _ hi _ hk ik)
    (cap _ hi _ hl il) (cap _ hj _ hk jk) (cap _ hj _ hl jl) (cap _ hk _ hl kl)
  minors := h.minors_nonneg hi hj hk hl
  det := h.quartet hi hj hk hl

def boundary (f : Face) (x y z u v w : ℝ) :=
  mean f x y u + mean f x z v + mean f y z w + mean f u v w

def Fourth (L : Kernel.Bank) (T : Spin.Table) (c : ℝ) (f : Face) (fee : ℝ) : Prop :=
  ∀ x y z u v w, Shape c x y z u v w →
    Kernel.four L T x y z u v w - boundary f x y z u v w ≤ fee

variable [Nonempty ι] {L : Kernel.Bank} {T : Spin.Table} {f : Face} {fee : ℝ}

theorem Fourth.bound (row : Fourth L T c f fee)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized S t) (cap : between S t c) (a : ι → ℝ)
    {U : Finset ι} (hu : U ∈ S.powersetCard 4) :
    Forms.overlap a (Kernel.canonical L T t) U -
      (∑ V ∈ U.powersetCard 3, faces f t V) ≤ fee := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hu
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩ := card_eq_four.mp size
  have hi := sub (show i ∈ ({i,j,k,l}:Finset ι) by simp)
  have hj := sub (show j ∈ ({i,j,k,l}:Finset ι) by simp)
  have hk := sub (show k ∈ ({i,j,k,l}:Finset ι) by simp)
  have hl := sub (show l ∈ ({i,j,k,l}:Finset ι) by simp)
  have z := legal₄ phys cap hi hj hk hl ij ik il jk jl kl
  rw [Kernel.quartet a h pass phys hi hj hk hl ij ik il jk jl kl,
    Forms.fourTriples ij ik il jk jl kl,faces_eq f phys ij ik jk,faces_eq f phys ij il jl,
    faces_eq f phys ik il kl,faces_eq f phys jk jl kl]
  exact row _ _ _ _ _ _ z

#print axioms faces_eq
#print axioms legal₄
#print axioms Fourth.bound
end Tuple
end D4
