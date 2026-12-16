import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Propagation on the four-dimensional contact lattice

Use the rotation in DFourRotation.lean. The lattice has integral coordinates
of a common parity. Four axis steps and one diagonal step generate it.
The argument uses the local contact sets without assuming connectivity or
coherence of the frames.
Paper: propagation, `window:propagation`.
-/

noncomputable section
namespace D4.Rigidity

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Frame := E ≃ₗᵢ[ℝ] E

/-- An arbitrary integer shift of the even grid in the all-ones direction. -/
def common (x : E) : Prop :=
  ∃ (k : Fin 4 → ℤ) (b : ℤ), ∀ i, x i = 2 * (k i : ℝ) + (b : ℝ)

def axis (i : Fin 4) : E := WithLp.toLp 2 (fun j => if j = i then 2 else 0)
def diag : E := WithLp.toLp 2 (fun _ => 1)
def generator (v : E) : Prop := v = diag ∨ ∃ i, v = axis i
def short (v : E) : Prop := common v ∧ ‖v‖ = 2

@[simp] lemma axis_coord (i j : Fin 4) : axis i j = if j = i then 2 else 0 := rfl
@[simp] lemma diag_coord (i : Fin 4) : diag i = 1 := rfl

lemma common_zero : common 0 := by
  exact ⟨fun _ => 0, 0, by simp⟩

lemma common_add {x y : E} (hx : common x) (hy : common y) : common (x + y) := by
  obtain ⟨k,b,hk⟩ := hx
  obtain ⟨l,c,hl⟩ := hy
  exact ⟨fun i => k i + l i, b+c, fun i => by simp only [PiLp.add_apply,hk,hl,Int.cast_add]; ring⟩

lemma common_neg {x : E} (hx : common x) : common (-x) := by
  obtain ⟨k,b,hk⟩ := hx
  exact ⟨fun i => -k i, -b, fun i => by simp only [PiLp.neg_apply,hk,Int.cast_neg]; ring⟩

lemma common_sub {x y : E} (hx : common x) (hy : common y) : common (x-y) := by
  rw [sub_eq_add_neg]
  exact common_add hx (common_neg hy)

lemma short_neg {x : E} (h : short x) : short (-x) :=
  ⟨common_neg h.1, by rw [norm_neg, h.2]⟩

lemma norm_two {x : E} (h : ∀ i, (x i)^2 = 1) : ‖x‖ = 2 := by
  have hh : ‖x‖^2 = 4 := by rw [EuclideanSpace.real_norm_sq_eq]; norm_num [h]
  nlinarith [norm_nonneg x]

lemma short_diag : short diag := by
  refine ⟨⟨fun _ => 0, 1, by simp⟩, norm_two ?_⟩
  simp

lemma short_axis (i : Fin 4) : short (axis i) := by
  refine ⟨⟨fun j => if j = i then 1 else 0, 0, ?_⟩, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [h]
  · have h : ‖axis i‖^2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [ite_pow]
    nlinarith [norm_nonneg (axis i)]

lemma single_flip (i : Fin 4) : short (diag - axis i) := by
  refine ⟨common_sub short_diag.1 (short_axis i).1, norm_two ?_⟩
  intro j
  by_cases h : j = i <;> norm_num [h]

lemma double_flip {i j : Fin 4} (h : i ≠ j) : ‖diag - axis i - axis j‖ = 2 := by
  apply norm_two
  intro k
  by_cases hk : k = i
  · subst k
    norm_num [h]
  by_cases hl : k = j <;> norm_num [hk,hl,Ne.symm h]

lemma gen_short {g : E} (hg : generator g) : short g := by
  rcases hg with rfl | ⟨i,rfl⟩
  · exact short_diag
  · exact short_axis i

lemma decompose {x : E} (hx : common x) :
    ∃ (k : Fin 4 → ℤ) (b : ℤ), x = b • diag + ∑ i, k i • axis i := by
  obtain ⟨k,b,hk⟩ := hx
  refine ⟨k,b,?_⟩
  ext j
  rw [hk, PiLp.add_apply]
  have hm : (∑ i, k i • axis i) j = ∑ i, (k i • axis i) j :=
    map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j) (fun i => k i • axis i) Finset.univ
  rw [hm]
  simp [zsmul_eq_mul]
  ring

/-- Induction over all signed walks in the five generators. -/
lemma walk {f : E → Prop} (zero : f 0)
    (step : ∀ x, f x → ∀ g, generator g → f (x+g) ∧ f (x-g))
    {y : E} (hy : common y) : f y := by
  have mul (x : E) (hx : f x) (g : E) (hg : generator g) (n : ℤ) :
      f (x + n • g) := by
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [add_smul,one_smul,← add_assoc]
      exact (step _ ih g hg).1
    | pred n ih =>
      rw [sub_smul,one_smul,← add_sub_assoc]
      exact (step _ ih g hg).2
  obtain ⟨k,b,rfl⟩ := decompose hy
  have on_grid (s : Finset (Fin 4)) : f (b • diag + ∑ i ∈ s, k i • axis i) := by
    induction s using Finset.induction_on with
    | empty => simpa using mul _ zero diag (.inl rfl) b
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (k i • axis i), ← add_assoc]
      exact mul _ ih _ (.inr ⟨i,rfl⟩) _
  exact on_grid Finset.univ

/-- Shared contacts suffice to recover every generator in a second lattice.
Here A will mean that the step belongs to this second lattice. -/
lemma shared_generators {A : E → Prop} {g : E}
    (sub : ∀ {x y}, A x → A y → A (x-y)) (hg : generator g) (gmem : A g)
    (overlap : ∀ z, short z → ‖z-g‖ = 2 → A z) :
    ∀ v, generator v → A v := by
  rcases hg with rfl | ⟨i,rfl⟩
  · rintro v (rfl | ⟨i,rfl⟩)
    · exact gmem
    · apply overlap _ (short_axis i)
      rw [norm_sub_rev]
      exact (single_flip i).2
  · have d : A diag := overlap _ short_diag (single_flip i).2
    rintro v (rfl | ⟨j,rfl⟩)
    · exact d
    · by_cases hj : j = i
      · subst j
        exact gmem
      have f := overlap _ (single_flip j) (double_flip hj)
      simpa only [sub_sub_cancel] using sub d f

/-- Include both signs of each generator, then use the integer walk. -/
lemma shared_lattice {A : E → Prop} {g : E}
    (zero : A 0) (sub : ∀ {x y}, A x → A y → A (x-y))
    (hg : generator g ∨ generator (-g)) (back : A (-g))
    (overlap : ∀ z, short z → ‖z-g‖ = 2 → A (z-g)) :
    ∀ v, common v → A v := by
  have neg {x} (h : A x) : A (-x) := by simpa using sub zero h
  have prev : A g := by simpa using neg back
  have both (z) (hz : short z) (dist : ‖z-g‖ = 2) : A z := by
    simpa only [sub_neg_eq_add,sub_add_cancel] using sub (overlap z hz dist) back
  have all : ∀ v, generator v → A v := by
    rcases hg with h | h
    · exact shared_generators sub h prev both
    · apply shared_generators sub h back
      intro z hz dist
      have d : ‖-z-g‖ = 2 := by
        rw [show -z-g = -(z- -g) by abel, norm_neg, dist]
      simpa using neg (both _ (short_neg hz) d)
  intro v hv
  refine walk zero ?_ hv
  intro x hx y hy
  exact ⟨by simpa only [sub_neg_eq_add] using sub hx (neg (all y hy)), sub hx (all y hy)⟩

/-- All contact vectors in a frame, with each frame allowed to depend on the site. -/
def shells (P : Set E) (L : Set E) : Prop :=
  ∀ p ∈ P, ∃ F : Frame, ∀ v, ‖v‖ = 2 → (p + F v ∈ P ↔ v ∈ L)

/-- At a propagated site we only need inclusion of the initial frame's shell. -/
def carries (P : Set E) (F : Frame) (p : E) : Prop :=
  p ∈ P ∧ ∀ v, short v → p + F v ∈ P

lemma cross {P : Set E} {F : Frame} {p g : E}
    (reg : shells P {x | common x}) (atp : carries P F p)
    (hg : generator g ∨ generator (-g)) : carries P F (p + F g) := by
  have sg : short g := by
    rcases hg with h | h
    · exact gen_short h
    · simpa using short_neg (gen_short h)
  have known := atp.2 g sg
  obtain ⟨Q,hQ⟩ := reg _ known
  let A := fun v => common (Q.symm (F v))
  have trans (z : E) (hz : ‖z‖ = 2) : p + F g + F z ∈ P ↔ A z := by
    have h := hQ (Q.symm (F z)) (by simp [hz])
    rw [Q.apply_symm_apply] at h
    exact h
  have all : ∀ v, common v → A v := by
    refine shared_lattice (A := A) (g := g) ?_ ?_ hg ?_ ?_
    · simpa only [A, map_zero] using common_zero
    · intro x y hx hy
      unfold A
      rw [map_sub, map_sub]
      exact common_sub hx hy
    · rw [← trans _ (by rw [norm_neg,sg.2]), map_neg, add_neg_cancel_right]
      exact atp.1
    · intro z hz d
      rw [← trans _ d, map_sub, add_assoc, add_sub_cancel]
      exact atp.2 z hz
  exact ⟨known, fun z hz => (trans _ hz.2).mpr (all _ hz.1)⟩

/-- The lattice generated at one site propagates to a subset of the packing.
No hypothesis on the contact graph is used. -/
theorem generated {P : Set E} {F : Frame} {p : E}
    (reg : shells P {x | common x}) (atp : carries P F p)
    (y : E) (hy : common y) : p + F y ∈ P := by
  have h : carries P F (p + F y) := by
    apply walk (f := fun x => carries P F (p + F x)) _ _ hy
    · simpa using atp
    intro x hx g hg
    constructor
    · rw [map_add, ← add_assoc]
      exact cross reg hx (.inl hg)
    · rw [sub_eq_add_neg, map_add, ← add_assoc]
      exact cross reg hx (.inr (by simpa using hg))
  exact h.1

#print axioms D4.Rigidity.walk
#print axioms D4.Rigidity.shared_lattice
#print axioms D4.Rigidity.cross
#print axioms D4.Rigidity.generated
end D4.Rigidity
