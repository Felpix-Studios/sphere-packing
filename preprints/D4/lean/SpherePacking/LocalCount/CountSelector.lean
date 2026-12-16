import CountSymm

/-! Exact identification of the two mixed shapes. The common factor
    in A includes both orders of the pair and the singleton. -/
noncomputable section
namespace D4
namespace Block
open Finset
variable {ι : Type*} [DecidableEq ι] [Nonempty ι] {P Q : Finset ι}
  {t : ι → ι → ℝ} {L : Kernel.Bank} {T : Spin.Table} {i j e f : ι}

theorem Draw.actualA (u : Draw) (a : ι → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized (P ∪ Q) t) (disj : Disjoint P Q)
    (hi : i ∈ P) (hj : j ∈ P) (he : e ∈ Q) (d : i ≠ j) :
    Forms.mixedA (u.instantiate (Kernel.canonical L T t) Q t a) a {i,j} e =
    u.mixed (Kernel.cross L T (t i j) (t i e) (t j e)) (Kernel.self L T 1)
      (t i j) (t i e) (t j e) (a e) := by
  have si := mem_union_left Q hi
  have sj := mem_union_left Q hj
  have se := mem_union_right P he
  rw [Forms.twoA _ _ _ d]
  simp only [instantiate,innerLabel disj hi,innerLabel disj hj,outerLabel he,
    Kernel.twoOrders h pass phys si sj se d,Kernel.sites h pass phys se se,
    phys.diagonal si,phys.diagonal sj,phys.diagonal se,
    phys.swap e i,phys.swap e j,phys.swap j i,
    u.pivotSymm true false,u.blendSymm (a e) (t j e) (t i e),
    globalSymm u.free true false]
  unfold mixed
  ring

theorem Draw.actualB (u : Draw) (a : ι → ℝ)
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized (P ∪ Q) t)
    (he : e ∈ Q) (hf : f ∈ Q) (d : e ≠ f) (i : ι) :
    Forms.mixedB (u.instantiate (Kernel.canonical L T t) Q t a) i {e,f} =
    u.doubleMixed (Kernel.self L T (t e f)) (t e f) (t i e) (t i f) := by
  have se := mem_union_right P he
  have sf := mem_union_right P hf
  rw [Forms.twoB _ _ d]
  simp only [instantiate,outerLabel he,outerLabel hf,
    Kernel.sites h pass phys se sf,Kernel.sites h pass phys sf se,
    phys.swap f e,u.pivotSymm true true (t i f) (t i e)]
  unfold doubleMixed
  ring

def Draw.signA (u : Draw) (L : Kernel.Bank) (T : Spin.Table) (V : ℝ → ℝ)
    (budget : ℝ) : Prop :=
  ∀ t x y, triangle u.c u.b₀ t x y →
    ∃ sx sy, 0 ≤ sx ∧ 0 ≤ sy ∧
      u.mixed (Kernel.cross L T t x y) (Kernel.self L T 1) t x y 0 +
        u.markSlack x y sx sy 0 ≤ budget ∧
      u.mixed (Kernel.cross L T t x y) (Kernel.self L T 1) t x y 1 +
        u.markSlack x y sx sy 1 ≤ budget + V t

def Draw.signB (u : Draw) (L : Kernel.Bank) (T : Spin.Table) (budget : ℝ) : Prop :=
  ∀ t x y, triangle (3/4) u.b₀ t x y →
    u.doubleMixed (Kernel.self L T t) t x y ≤ budget

theorem Draw.mixedACert (u : Draw) {a : ι → ℝ} {V : ℝ → ℝ} {budget : ℝ}
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized (P ∪ Q) t) (disj : Disjoint P Q)
    (pa : ∀ e ∈ Q, 0 ≤ a e ∧ a e ≤ 1) (cp : between P t u.c)
    (cx : ∀ i ∈ P, ∀ e ∈ Q, t i e ≤ u.bound (a e))
    (row : u.signA L T V budget) {I : Finset ι} (hI : I ∈ P.powersetCard 2)
    (he : e ∈ Q) :
    Forms.mixedA (u.instantiate (Kernel.canonical L T t) Q t a) a I e ≤
      budget + a e * Forms.edge (fun i j => V (t i j)) I := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hI
  obtain ⟨i,j,d,rfl⟩ := card_eq_two.mp size
  have hi := sub (show i ∈ ({i,j} : Finset ι) by simp)
  have hj := sub (show j ∈ ({i,j} : Finset ι) by simp)
  have si := mem_union_left Q hi
  have sj := mem_union_left Q hj
  have se := mem_union_right P he
  have v : Forms.edge (fun i j => V (t i j)) {i,j} = V (t i j) := by
    rw [Forms.edgeEq _ d,phys.swap j i]; ring
  rw [u.actualA a h pass phys disj hi hj he d,v]
  exact u.fromEndpoints (pa _ he).1 (pa _ he).2
    (phys.floor si sj) (cp _ hi _ hj d) (phys.floor si se) (phys.floor sj se)
    (cx _ hi _ he) (cx _ hj _ he) (phys.minor si sj se) (row _ _ _)

theorem Draw.mixedBCert (u : Draw) {a : ι → ℝ} {budget : ℝ}
    (h : Kernel.valid L) (pass : Spin.Table.Pass T 14)
    (phys : Physical.Realized (P ∪ Q) t)
    (pa : ∀ e ∈ Q, 0 ≤ a e ∧ a e ≤ 1) (cq : between Q t (3/4))
    (cx : ∀ i ∈ P, ∀ e ∈ Q, t i e ≤ u.bound (a e))
    (row : u.signB L T budget) (hi : i ∈ P) {J : Finset ι} (hJ : J ∈ Q.powersetCard 2) :
    Forms.mixedB (u.instantiate (Kernel.canonical L T t) Q t a) i J ≤ budget := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hJ
  obtain ⟨e,f,d,rfl⟩ := card_eq_two.mp size
  have he := sub (show e ∈ ({e,f} : Finset ι) by simp)
  have hf := sub (show f ∈ ({e,f} : Finset ι) by simp)
  have si := mem_union_left Q hi
  have se := mem_union_right P he
  have sf := mem_union_right P hf
  have z := phys.minor se sf si
  rw [phys.swap e i,phys.swap f i] at z
  rw [u.actualB a h pass phys he hf d i]
  exact row _ _ _ ⟨phys.floor se sf,cq _ he _ hf d,
    phys.floor si se,(cx _ hi _ he).trans (u.bound_le (pa _ he).1),
    phys.floor si sf,(cx _ hi _ hf).trans (u.bound_le (pa _ hf).1),z⟩

#print axioms Draw.actualA
#print axioms Draw.actualB
#print axioms Draw.mixedACert
#print axioms Draw.mixedBCert
end Block
end D4
