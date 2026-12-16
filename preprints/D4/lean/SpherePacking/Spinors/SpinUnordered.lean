import CountSpin

/-!
# D4 kernel banks on unordered observations

Represent a singleton by two copies of its site. The actually evaluated
six-variable polynomial is independent of either pair order. The
argument uses only the physical realization and the checked table.
-/

noncomputable section
namespace D4.Kernel
open Finset
open scoped RealInnerProductSpace Classical

variable {ι : Type*} {U : Finset ι} {t : ι → ι → ℝ} {P : Spin.Table} {L : Bank}
variable {x y z w : ι}

def onSites (L : Bank) (P : Spin.Table) (t : ι → ι → ℝ)
    (p q : Bool) (x y z w : ι) :=
  value L P p q (t x y) (t z w) (t x z) (t x w) (t y z) (t y w)

theorem reverse_left (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) (p q : Bool) (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hw : w ∈ U) :
    onSites L P t p q y x z w = onSites L P t p q x y z w := by
  obtain ⟨u,u1,rfl⟩ := phys
  unfold onSites value
  congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨b,e,_⟩ := h r hr
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  dsimp only
  rw [pass.entry_eq b (e i hi) (e j hj) (u1 _ hy) (u1 _ hx) (u1 _ hz) (u1 _ hw),
    pass.entry_eq b (e i hi) (e j hj) (u1 _ hx) (u1 _ hy) (u1 _ hz) (u1 _ hw),
    Spin.pair_swap_left (e i hi), real_inner_comm (u x) (u y)]

theorem reverse_right (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) (p q : Bool) (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hw : w ∈ U) :
    onSites L P t p q x y w z = onSites L P t p q x y z w := by
  obtain ⟨u,u1,rfl⟩ := phys
  unfold onSites value
  congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨b,e,_⟩ := h r hr
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  dsimp only
  rw [pass.entry_eq b (e i hi) (e j hj) (u1 _ hx) (u1 _ hy) (u1 _ hw) (u1 _ hz),
    pass.entry_eq b (e i hi) (e j hj) (u1 _ hx) (u1 _ hy) (u1 _ hz) (u1 _ hw),
    Spin.pair_swap_right (e j hj), real_inner_comm (u z) (u w)]

theorem onSites_symm (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) (p q : Bool) (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hw : w ∈ U) :
    onSites L P t p q x y z w = onSites L P t q p z w x y := by
  obtain ⟨u,u1,rfl⟩ := phys
  unfold onSites value
  congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨b,e,_⟩ := h r hr
  unfold Part.eval
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  dsimp only
  rw [pass.entry_eq b (e i hi) (e j hj) (u1 _ hx) (u1 _ hy) (u1 _ hz) (u1 _ hw),
    pass.entry_eq b (e j hj) (e i hi) (u1 _ hz) (u1 _ hw) (u1 _ hx) (u1 _ hy),
    Spin.pair_symm, Table.value, Table.get_symm, mul_comm (r.power i p _)]
  rfl

variable [DecidableEq ι]

def Endpoint (I : Finset ι) (k : ι × ι) := I = {k.1,k.2}

def select [Nonempty ι] (I : Finset ι) : ι × ι :=
  if h : ∃ k, Endpoint I k then Classical.choose h else Classical.choice inferInstance

theorem selected [Nonempty ι] (x y : ι) :
    select ({x,y} : Finset ι) = (x,y) ∨ select ({x,y} : Finset ι) = (y,x) := by
  have hex : ∃ k : ι × ι, Endpoint {x,y} k := ⟨(x,y),rfl⟩
  have h : Endpoint {x,y} (select {x,y}) := by
    rw [select,dif_pos hex]
    exact Classical.choose_spec hex
  unfold Endpoint at h
  generalize select ({x,y} : Finset ι) = k at *
  obtain ⟨a,b⟩ := k
  change ({x,y} : Finset ι) = {a,b} at h
  have ha : a = x ∨ a = y := by
    have m : a ∈ ({x,y} : Finset ι) := by rw [h];simp
    simpa using m
  have hb : b = x ∨ b = y := by
    have m : b ∈ ({x,y} : Finset ι) := by rw [h];simp
    simpa using m
  have m : x ∈ ({a,b} : Finset ι) := by rw [← h];simp
  have n : y ∈ ({a,b} : Finset ι) := by rw [← h];simp
  simp only [mem_insert,mem_singleton] at m n
  simp only [Prod.mk.injEq]
  grind

def single (I : Finset ι) := decide (I.card=1)

def canonical [Nonempty ι] (L : Bank) (P : Spin.Table) (t : ι → ι → ℝ) :=
  contract L P t (fun I => (select I).1) (fun I => (select I).2) single

theorem canonical_at [Nonempty ι] (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U) :
    canonical L P t {x,y} {z,w} =
    onSites L P t (decide (x=y)) (decide (z=w)) x y z w := by
  have s (i j : ι) : single {i,j} = decide (i=j) := by
    by_cases eq : i = j <;> simp [single,eq]
  unfold canonical contract
  dsimp only
  rw [s,s]
  rcases selected x y with a|a <;> rcases selected z w with b|b <;> rw [a,b]
  · rfl
  · exact reverse_right h pass phys _ _ hx hy hz hw
  · exact reverse_left h pass phys _ _ hx hy hz hw
  · exact (reverse_left h pass phys _ _ hx hy hw hz).trans
      (reverse_right h pass phys _ _ hx hy hz hw)

theorem canonical_psd [Nonempty ι] (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) {S : Finset (Finset ι)}
    (sub : ∀ I ∈ S, I ⊆ U) (size : ∀ I ∈ S, I.card=1 ∨ I.card=2) :
    Zonal.PSD S (canonical L P t) := by
  have endpoints (I : Finset ι) (hi : I ∈ S) : (select I).1 ∈ U ∧ (select I).2 ∈ U := by
    have e : ∃ x y, I = {x,y} := by
      rcases size I hi with a|a
      · obtain ⟨x,rfl⟩ := card_eq_one.mp a
        exact ⟨x,x,by simp⟩
      · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp a
        exact ⟨x,y,rfl⟩
    obtain ⟨x,y,rfl⟩ := e
    have hx := sub {x,y} hi (show x ∈ ({x,y} : Finset ι) by simp)
    have hy := sub {x,y} hi (show y ∈ ({x,y} : Finset ι) by simp)
    rcases selected x y with a|a <;> rw [a] <;> simp [hx,hy]
  exact positive h pass phys (fun _ hi => (endpoints _ hi).1)
    (fun _ hi => (endpoints _ hi).2) _

theorem canonical_pairs [Nonempty ι] (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) :
    Zonal.PSD (U.powersetCard 2) (canonical L P t) :=
  canonical_psd h pass phys (fun _ hi => (mem_powersetCard.mp hi).1)
    fun _ hi => Or.inr (mem_powersetCard.mp hi).2

theorem canonical_mixed [Nonempty ι] {A B : Finset ι}
    (h : valid L) (pass : Spin.Table.Pass P 14) (phys : Physical.Realized (A ∪ B) t) :
    Zonal.PSD (A.powersetCard 2 ∪ B.powersetCard 1) (canonical L P t) := by
  apply canonical_psd h pass phys
  · intro I hi
    rcases mem_union.mp hi with l|r
    · exact (mem_powersetCard.mp l).1.trans subset_union_left
    · exact (mem_powersetCard.mp r).1.trans subset_union_right
  · intro I hi
    rcases mem_union.mp hi with l|r
    · exact Or.inr (mem_powersetCard.mp l).2
    · exact Or.inl (mem_powersetCard.mp r).2

#print axioms reverse_left
#print axioms reverse_right
#print axioms onSites_symm
#print axioms canonical_at
#print axioms canonical_psd
#print axioms canonical_pairs
#print axioms canonical_mixed
end D4.Kernel
