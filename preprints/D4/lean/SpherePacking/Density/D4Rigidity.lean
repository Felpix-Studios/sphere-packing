import DFourRotation

/-!
# A regular contact shell at every centre forces the scaled D4 packing

The propagation theorem produces an entire lattice. Independent rounding
to the two parity classes rules out every possible extra component.
This implication is valid without periodicity.
Paper: propagation, `window:propagation`.
-/

noncomputable section
namespace D4.Rigidity

/-- One parity grid in the rotated coordinate model. -/
def grid (b : ℤ) : Set E := {y | ∃ k : Fin 4 → ℤ, ∀ i, y i = 2 * (k i : ℝ) + (b : ℝ)}

lemma grid_common {x : E} {b : ℤ} (hx : x ∈ grid b) : common x := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,b,hk⟩

/-- On either half of a length-two interval, the distances to the two
chosen integers add to one. -/
lemma rounding (x : ℝ) : ∃ a b : ℤ,
    (x-2*(a:ℝ))^2 + (x-(2*(b:ℝ)+1))^2 ≤ 1 := by
  let k := ⌊x/2⌋
  have hlo : 2*(k:ℝ) ≤ x := by
    dsimp [k]
    linarith only [Int.floor_le (x/2)]
  have hhi : x ≤ 2*(k:ℝ) + 2 := by
    dsimp [k]
    linarith only [Int.lt_floor_add_one (x/2)]
  rcases le_total x (2*(k:ℝ)+1) with h|h
  · exact ⟨k,k,by nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h)]⟩
  · refine ⟨k+1,k,?_⟩
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi)]

lemma two_grids_near (x : E) :
    ∃ a ∈ grid 0, ∃ b ∈ grid 1, ∀ i, (x i - a i)^2 + (x i - b i)^2 ≤ 1 := by
  choose k l h using fun i => rounding (x i)
  exact ⟨WithLp.toLp 2 (fun i => 2 * (k i : ℝ)), ⟨k, fun i => by simp⟩,
    WithLp.toLp 2 (fun i => 2 * (l i : ℝ) + 1), ⟨l, fun i => by simp⟩, h⟩

lemma common_cover (x : E) : ∃ y, common y ∧ ‖x-y‖^2 ≤ 2 := by
  obtain ⟨a,ha,b,hb,h⟩ := two_grids_near x
  have t : ‖x-a‖^2 + ‖x-b‖^2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by norm_num
  rcases le_total (‖x-a‖^2) (‖x-b‖^2) with u|u
  · exact ⟨a,grid_common ha,by linarith⟩
  · exact ⟨b,grid_common hb,by linarith⟩

lemma scaled_cover (x : E) : ∃ y ∈ scaledD4, ‖x-y‖^2 ≤ 2 := by
  obtain ⟨z,hz,h⟩ := common_cover (pair x)
  refine ⟨pair z, common_scaled hz, ?_⟩
  rw [← pair_pair x, ← map_sub, LinearIsometryEquiv.norm_map]
  exact h

/-- Any isometric translated copy of the lattice inside a packing is the
entire packing. No connectedness assumption is needed. -/
lemma no_extra {P : Set E} (sep : P.Pairwise fun x y => 2 ≤ dist x y)
    {p : E} {F : Frame} (inside : ∀ v ∈ scaledD4, p + F v ∈ P) :
    P = (fun v => p + F v) '' scaledD4 := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,d⟩ := scaled_cover (F.symm (x-p))
    refine ⟨v,hv,?_⟩
    by_contra ne
    have far : 2 ≤ dist x (p + F v) := sep hx (inside v hv) (Ne.symm ne)
    have eq : dist x (p + F v) = ‖F.symm (x-p) - v‖ := by
      rw [dist_eq_norm, ← LinearIsometryEquiv.norm_map F (F.symm (x-p) - v),
          map_sub, F.apply_symm_apply, sub_add_eq_sub_sub]
    rw [eq] at far
    nlinarith only [d,far]
  · rintro ⟨v,hv,rfl⟩
    exact inside v hv

theorem rigid_common {P : Set E} (ne : P.Nonempty)
    (sep : P.Pairwise fun x y => 2 ≤ dist x y) (reg : shells P {x | common x}) :
    ∃ p ∈ P, ∃ F : Frame, P = (fun v => p + F v) '' scaledD4 := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨Q,hQ⟩ := reg p hp
  have atp : carries P Q p := ⟨hp,fun z hz => (hQ z hz.2).mpr hz.1⟩
  refine ⟨p,hp,pair.trans Q,no_extra sep ?_⟩
  intro v hv
  exact generated reg atp (pair v) (scaled_common hv)

/-- A nonempty, two-separated packing in dimension four whose contact
vectors at every point form a rotated scaled D4 shell is one translated
and rotated copy of the entire scaled lattice. -/
theorem rigid {P : Set E} (ne : P.Nonempty)
    (sep : P.Pairwise fun x y => 2 ≤ dist x y)
    (reg : ∀ p ∈ P, ∃ F : Frame, ∀ v, ‖v‖ = 2 → (p + F v ∈ P ↔ v ∈ scaledD4)) :
    ∃ p ∈ P, ∃ F : Frame, P = (fun v => p + F v) '' scaledD4 :=
  rigid_common ne sep (scaled_shells reg)

#print axioms D4.Rigidity.scaled_cover
#print axioms D4.Rigidity.no_extra
#print axioms D4.Rigidity.rigid
end D4.Rigidity
