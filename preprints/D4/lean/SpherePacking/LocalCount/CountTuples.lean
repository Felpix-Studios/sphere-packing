import CountSelector

/-! Expansion on explicitly labelled distinct triples and quartets.
    The auxiliary sum takes every order before exploiting symmetry. -/
noncomputable section
namespace D4.Forms
open Finset
variable {ι : Type*} [DecidableEq ι] {i j k l : ι}

lemma insertSum {x : ι} {s : Finset ι} (h : x ∉ s) (n : ℕ) (f : Finset ι → ℝ) :
    (∑ I ∈ (insert x s).powersetCard (n+1), f I) =
    (∑ I ∈ s.powersetCard (n+1), f I) + ∑ I ∈ s.powersetCard n, f (insert x I) := by
  have omitX {I : Finset ι} {a : ℕ} (hi : I ∈ s.powersetCard a) : x ∉ I :=
    fun e => h ((mem_powersetCard.mp hi).1 e)
  have d : Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert x)) := by
    refine disjoint_left.mpr fun I hi hj => ?_
    obtain ⟨J,_,rfl⟩ := mem_image.mp hj
    exact omitX hi (mem_insert_self _ _)
  rw [powersetCard_succ_insert h n,sum_union d,sum_image]
  intro I hi J hj e
  simpa [erase_insert (omitX hi),erase_insert (omitX hj)] using
    congrArg (fun I : Finset ι => I.erase x) e

omit [DecidableEq ι] in
lemma capSum {s : Finset ι} {n : ℕ} (h : s.card = n) (f : Finset ι → ℝ) :
    (∑ I ∈ s.powersetCard n, f I) = f s := by
  rw [← h,powersetCard_self,sum_singleton]

lemma threeSum (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (f : Finset ι → ℝ) :
    (∑ I ∈ ({i,j,k}:Finset ι).powersetCard 2, f I) = f {i,j}+f {i,k}+f {j,k} := by
  have n : ({j,k}:Finset ι).card = 2 := card_eq_two.mpr ⟨j,k,jk,rfl⟩
  rw [insertSum (by simp [ij,ik]) 1,capSum n,Incidence.sumOne,
    sum_insert (by simp [jk]),sum_singleton]
  ring

lemma fourPairs (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (f : Finset ι → ℝ) :
    (∑ I ∈ ({i,j,k,l}:Finset ι).powersetCard 2, f I) =
    f {i,j}+f {i,k}+f {i,l}+f {j,k}+f {j,l}+f {k,l} := by
  rw [insertSum (by simp [ij,ik,il]) 1,threeSum jk jl kl,Incidence.sumOne,
    sum_insert (by simp [jk,jl]),sum_insert (by simp [kl]),sum_singleton]
  ring

lemma fourTriples (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (f : Finset ι → ℝ) :
    (∑ I ∈ ({i,j,k,l}:Finset ι).powersetCard 3, f I) =
    f {i,j,k}+f {i,j,l}+f {i,k,l}+f {j,k,l} := by
  have n : ({j,k,l}:Finset ι).card = 3 := card_eq_three.mpr ⟨j,k,l,jk,jl,kl,rfl⟩
  rw [insertSum (by simp [ij,ik,il]) 2,capSum n,threeSum jk jl kl]
  ring

lemma overlap₂ (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ) (ij : i ≠ j) :
    overlap w K {i,j} = w i * w j * K {i,j} {i,j} := by
  have n : ({i,j}:Finset ι).card = 2 := card_eq_two.mpr ⟨i,j,ij,rfl⟩
  rw [overlap,capSum n,capSum n]
  simp [ij]

lemma meet (_ij : i ≠ j) (_ik : i ≠ k) (jk : j ≠ k) :
    ({i,j}:Finset ι) ∩ {i,k} = {i} := by
  ext x
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

lemma threeOff (H : ι → ι → ι → ℝ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    off H {i,j,k} = (H i j k + H i k j)/2 +
      (H j i k + H j k i)/2 + (H k i j + H k j i)/2 := by
  simp [off,ij,ik,jk,erase_insert_of_ne,edgeEq _ jk,edgeEq _ ik,edgeEq _ ij]
  ring

lemma overlap₃ (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    overlap w K {i,j,k} =
      w i * (K {i,j} {i,k} + K {i,k} {i,j}) +
      w j * (K {j,i} {j,k} + K {j,k} {j,i}) +
      w k * (K {k,i} {k,j} + K {k,j} {k,i}) := by
  have a : ({i,j}:Finset ι) ≠ {i,j,k} := by
    intro h
    have z : k ∈ ({i,j}:Finset ι) := by rw [h]; simp
    simp [ik.symm,jk.symm] at z
  have b : ({i,k}:Finset ι) ≠ {i,j,k} := by
    intro h
    have z : j ∈ ({i,k}:Finset ι) := by rw [h]; simp
    simp [ij.symm,jk] at z
  have c : ({j,k}:Finset ι) ≠ {i,j,k} := by
    intro h
    have z : i ∈ ({j,k}:Finset ι) := by rw [h]; simp
    simp [ij,ik] at z
  have ab : ({i,j}:Finset ι) ∪ {i,k} = {i,j,k} := by ext; simp
  have ac : ({i,j}:Finset ι) ∪ {j,k} = {i,j,k} := by ext; simp
  have bc : ({i,k}:Finset ι) ∪ {j,k} = {i,j,k} := by ext; simp; tauto
  have ba : ({i,k}:Finset ι) ∪ {i,j} = {i,j,k} := (union_comm _ _).trans ab
  have ca : ({j,k}:Finset ι) ∪ {i,j} = {i,j,k} := (union_comm _ _).trans ac
  have cb : ({j,k}:Finset ι) ∪ {i,k} = {i,j,k} := (union_comm _ _).trans bc
  simp only [overlap,threeSum ij ik jk,ab,ac,bc,ba,ca,cb,union_idempotent,
    if_pos,if_neg a,if_neg b,if_neg c]
  rw [meet ij ik jk,meet ik ij jk.symm,pair_comm i j,meet ij.symm jk ik,
    meet jk ij.symm ik.symm,pair_comm i k,pair_comm j k,meet ik.symm jk.symm ij,
    meet jk.symm ik.symm ij.symm]
  simp only [prod_singleton]
  ring

lemma completeRow {U I : Finset ι} (n : U.card = 4) (hi : I ∈ U.powersetCard 2)
    (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ) :
    (∑ J ∈ U.powersetCard 2, if I ∪ J = U then (∏ k ∈ I ∩ J, w k)*K I J else 0) =
    K I (U \ I) := by
  obtain ⟨s,size⟩ := mem_powersetCard.mp hi
  have c : (U \ I).card = 2 := by rw [card_sdiff_of_subset s,n,size]
  rw [sum_eq_single_of_mem (U \ I) (mem_powersetCard.mpr ⟨sdiff_subset,c⟩)]
  · rw [union_sdiff_of_subset s,if_pos rfl,disjoint_iff_inter_eq_empty.mp
      (show Disjoint I (U \ I) from disjoint_sdiff_self_right),prod_empty,one_mul]
  · intro J hj neq
    refine if_neg fun e => neq (eq_of_subset_of_card_le (s:=U \ I) ?_
      ((mem_powersetCard.mp hj).2.trans c.symm).le).symm
    intro x hx
    have h := (mem_sdiff.mp hx).1
    rw [← e] at h
    exact (mem_union.mp h).resolve_left (mem_sdiff.mp hx).2

lemma overlap₄ (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    overlap w K {i,j,k,l} =
      (K {i,j} {k,l} + K {k,l} {i,j}) + (K {i,k} {j,l} + K {j,l} {i,k}) +
      (K {i,l} {j,k} + K {j,k} {i,l}) := by
  have n : ({i,j,k,l}:Finset ι).card = 4 :=
    card_eq_four.mpr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩
  have r : overlap w K {i,j,k,l} =
      ∑ I ∈ ({i,j,k,l}:Finset ι).powersetCard 2, K I ({i,j,k,l} \ I) :=
    sum_congr rfl fun _ hi => completeRow n hi w K
  rw [r,fourPairs ij ik il jk jl kl]
  simp [sdiff_insert,sdiff_singleton_eq_erase,erase_insert_of_ne,ij,ik,il,jk,jl,kl]
  ring

#print axioms overlap₂
#print axioms threeOff
#print axioms overlap₃
#print axioms overlap₄
end D4.Forms

namespace D4.Kernel
open Finset
variable {ι : Type*} [DecidableEq ι] [Nonempty ι] {S : Finset ι}
  {t : ι → ι → ℝ} {L : Bank} {T : Spin.Table} {i j k l : ι}

def four (L : Bank) (T : Spin.Table) (x y z u v w : ℝ) :=
  2 * (value L T false false x w y z u v + value L T false false y v x z u w +
    value L T false false z u x y v w)

theorem bothWays (h : valid L) (pass : Spin.Table.Pass T 14) (phys : Physical.Realized S t)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) (ij : i ≠ j) (kl : k ≠ l) :
    canonical L T t {i,j} {k,l} + canonical L T t {k,l} {i,j} =
      2 * onSites L T t false false i j k l := by
  rw [pairs h pass phys hi hj hk hl ij kl,pairs h pass phys hk hl hi hj kl ij,
    onSites_symm h pass phys false false hk hl hi hj,← two_mul]

theorem quartet (w : ι → ℝ) (h : valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized S t)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    Forms.overlap w (canonical L T t) {i,j,k,l} =
      four L T (t i j) (t i k) (t i l) (t j k) (t j l) (t k l) := by
  rw [Forms.overlap₄ _ _ ij ik il jk jl kl,bothWays h pass phys hi hj hk hl ij kl,
    bothWays h pass phys hi hk hj hl ik jl,bothWays h pass phys hi hl hj hk il jk]
  simp only [onSites,phys.swap k j,phys.swap l j,phys.swap l k,four,mul_add]

theorem triple (w : ι → ℝ) (h : valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized S t) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Forms.overlap w (canonical L T t) {i,j,k} =
      w i * common L T (t i j) (t i k) (t j k) +
      w j * common L T (t j k) (t i j) (t i k) +
      w k * common L T (t i k) (t j k) (t i j) := by
  rw [Forms.overlap₃ _ _ ij ik jk,commonEq h pass phys hi hj hk ij ik,
    add_comm (canonical L T t {j,i} {j,k}),commonEq h pass phys hj hk hi jk ij.symm,
    commonEq h pass phys hk hi hj ik.symm jk.symm,phys.swap k i,phys.swap j i,phys.swap k j]

#print axioms quartet
#print axioms triple
end D4.Kernel
