import CountPureSigns

/-! The symmetries of the spin kernel hold on every legal triple.
Realize its Gram matrix with three explicit vectors. At a boundary with
rank one or two the extra coordinates can vanish. -/
noncomputable section
namespace D4.Pin.Charge.Polynomial
open Physical Spin D4.Tuple
open scoped RealInnerProductSpace

private theorem coordinates {c x y z : ℝ} (hc : c ≤ 1)
    (h : Block.triangle c c x y z) :
    ∃ a b d : ℝ, x^2 + a^2 = 1 ∧ y^2 + b^2 + d^2 = 1 ∧ x*y + a*b = z := by
  obtain ⟨lx,hx,ly,hy,_,_,g⟩ := h
  have A : 0 ≤ 1-x^2 := by nlinarith [hx.trans hc]
  have B : 0 ≤ 1-y^2 := by nlinarith [hy.trans hc]
  let a := Real.sqrt (1-x^2)
  have aa : a^2 = 1-x^2 := Real.sq_sqrt A
  have C : (z-x*y)^2 ≤ a^2 * (1-y^2) := by
    rw [aa]
    unfold det₃ at g
    linarith only [g]
  let b := (z-x*y) / a
  have ab : a*b = z-x*y := by
    unfold b
    by_cases ha : a = 0
    · rw [ha] at C ⊢
      simp only [zero_mul]
      nlinarith only [C,sq_nonneg (z-x*y)]
    exact mul_div_cancel₀ _ ha
  have D : 0 ≤ 1-y^2-b^2 := by
    by_cases ha : a = 0
    · simpa [b,ha] using B
    rw [← ab,mul_pow] at C
    exact sub_nonneg.mpr (le_of_mul_le_mul_left C (sq_pos_of_ne_zero ha))
  exact ⟨a,b,Real.sqrt (1-y^2-b^2),by linarith only [aa],
    by rw [Real.sq_sqrt D]; ring,by linarith only [ab]⟩

private theorem realize {c x y z : ℝ} (hc : c ≤ 1) (h : Block.triangle c c x y z) :
    ∃ t : Fin 3 → Fin 3 → ℝ, Realized Finset.univ t ∧
      t 0 1 = x ∧ t 0 2 = y ∧ t 1 2 = z := by
  obtain ⟨a,b,d,X,Y,Z⟩ := coordinates hc h
  let u : Fin 3 → E := ![vec 1 0 0 0,vec x a 0 0,vec y b d 0]
  refine ⟨fun i j => ⟪u i,u j⟫,⟨u,?_,rfl⟩,?_,?_,?_⟩
  · intro i _
    apply norm_of_sq
    fin_cases i <;> simp [u,vec_sq,X,Y]
  · change ⟪vec 1 0 0 0,vec x a 0 0⟫ = x
    rw [vec_inner]
    change 1*x + 0*a + 0*0 + 0*0 = x
    ring
  · change ⟪vec 1 0 0 0,vec y b d 0⟫ = y
    rw [vec_inner]
    change 1*y + 0*b + 0*d + 0*0 = y
    ring
  · change ⟪vec x a 0 0,vec y b d 0⟫ = z
    rw [vec_inner]
    change x*y + a*b + 0*d + 0*0 = z
    simpa using Z

/-- Pairing two edges at a common vertex and pairing one edge with a
singleton inherit their symmetries from unordered physical observations. -/
theorem kernel_permute (r : Profile) {c x y z : ℝ} (hc : c ≤ 1)
    (h : Block.triangle c c x y z) :
    r.center x y z = r.center y x z ∧
    Kernel.cross r.L r.T x y z = Kernel.cross r.L r.T x z y := by
  obtain ⟨t,T,rfl,rfl,rfl⟩ := realize hc h
  have i := Finset.mem_univ (0 : Fin 3)
  have j := Finset.mem_univ (1 : Fin 3)
  have k := Finset.mem_univ (2 : Fin 3)
  constructor
  · have left := Kernel.commonEq r.valid r.pass T i j k (by decide) (by decide)
    have right := Kernel.commonEq r.valid r.pass T i k j (by decide) (by decide)
    rw [T.swap 2 1] at right
    rw [Profile.center,Profile.center,r.symm,← left,← right,add_left_inj,add_comm]
  · have left := Kernel.twoOrders r.valid r.pass T i j k (by decide)
    have right := Kernel.twoOrders r.valid r.pass T j i k (by decide)
    rw [T.swap 1 0,Finset.pair_comm 1 0] at right
    exact left.symm.trans right

#print axioms kernel_permute
end D4.Pin.Charge.Polynomial
