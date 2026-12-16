import SpinGrade

/-! Graded shifts for the seven indeterminates and the middle coefficients
and discriminants occurring in the central recurrence. -/
noncomputable section
namespace D4.Spin.Digits
variable {p : Rad} {l r v : ℤ} {w : ℕ} {F : Func}

@[simp] theorem sw_zero (x : ℤ) : sw 0 x = x := by simp [sw]
theorem sw_add (m n : ℕ) (x : ℤ) : sw (m+n) x = sw m (sw n x) := by
  simp only [sw,Int.shiftLeft_eq,pow_add]
  ring

theorem Rep.a (h : Rep p l r v w F) :
    Rep p (l+1) r v w (fun x z => x.a * F x z) := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨1,0,0,0,0⟩,0,0⟩

theorem Rep.b (h : Rep p l r v w F) :
    Rep p (l+1) r (sw p.b v) w (fun x z => x.b * F x z) := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,1,0,0,0⟩,0,0⟩

theorem Rep.c (h : Rep p l r v w F) :
    Rep p l (r+1) v w (fun x z => x.c * F x z) := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,0,1,0,0⟩,0,0⟩

theorem Rep.d (h : Rep p l r v w F) :
    Rep p l (r+1) (sw p.d v) w (fun x z => x.d * F x z) := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,0,0,1,0⟩,0,0⟩

theorem Rep.z (h : Rep p l r v w F) :
    Rep p l r (sw p.z v) w (fun x z => z * F x z) := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,0,0,0,1⟩,0,0⟩

theorem Rep.upL (h : Rep p l r v w F) :
    Rep p (l+2) r (sw p.r v) w F := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,0,0,0,0⟩,1,0⟩

theorem Rep.upR (h : Rep p l r v w F) :
    Rep p l (r+2) (sw p.h v) w F := by
  simpa [Tag.left,Tag.right,Tag.pos,Sparse.mono] using
    h.mul ⟨⟨0,0,0,0,0⟩,0,1⟩

theorem Rep.cr (h : Rep p l r v w F) :
    Rep p (l+1) (r+1) (cross p v) (2*w)
      (fun x z => (x.a*x.d-x.b*x.c)*F x z) :=
  (h.d.a.sub h.c.b).coerce rfl rfl rfl (by omega) (by intros; ring)

theorem Rep.sq (h : Rep p l r v w F) :
    Rep p (l+2) (r+2) (square p v) (9*w)
      (fun x z => x.S * F x z) := by
  have l₁ : l+1+1 = l+2 := by omega
  have r₁ : r+1+1 = r+2 := by omega
  have x₁ := h.cr.cr
  have x₂ := (h.a.a.sub h.b.b).upR
  have x₃ := (h.c.c.sub h.d.d).upL
  rw [l₁,r₁] at x₁
  rw [l₁] at x₂
  rw [r₁] at x₃
  refine (((x₁.add x₂).add x₃).sub h.upR.upL).coerce rfl rfl ?_ (by omega) ?_
  · simp only [square,two_mul,sw_add]
  · intro x z
    unfold Coord.S
    ring

theorem Rep.midB (h : Rep p l r v w F) :
    Rep p (l+1) r (mid p p.b v) (4*w)
      (fun x z => (x.B z).m * F x z) :=
  ((h.a.sub h.b).add (h.a.add h.b).z).coerce rfl rfl rfl (by omega)
    (by intros; simp only [Coord.B]; ring)

theorem Rep.midD (h : Rep p l r v w F) :
    Rep p l (r+1) (mid p p.d v) (4*w)
      (fun x z => (x.D z).m * F x z) :=
  ((h.c.sub h.d).add (h.c.add h.d).z).coerce rfl rfl rfl (by omega)
    (by intros; simp only [Coord.D]; ring)

theorem Rep.auxB (h : Rep p l r v w F) :
    Rep p (l+1) r (aux p p.b v) (4*w)
      (fun x z => x.U z * F x z) :=
  ((h.a.add h.b).z.sub (h.a.sub h.b)).coerce rfl rfl rfl (by omega)
    (by intros; simp only [Coord.U]; ring)

theorem Rep.auxD (h : Rep p l r v w F) :
    Rep p l (r+1) (aux p p.d v) (4*w)
      (fun x z => x.V z * F x z) :=
  ((h.c.add h.d).z.sub (h.c.sub h.d)).coerce rfl rfl rfl (by omega)
    (by intros; simp only [Coord.V]; ring)

theorem Rep.diagB (h : Rep p l r v w F) :
    Rep p (l+2) r (diag p p.b p.r v) (20*w)
      (fun x z => ((x.U z)^2+4*z) * F x z) := by
  have a := h.auxB.auxB
  rw [show l+1+1 = l+2 by omega] at a
  refine (a.add (h.upL.z.num 4)).coerce rfl rfl ?_ ?_ ?_
  · rw [diag,sw_add]
  · change 4*(4*w)+4*w ≤ 20*w
    omega
  · intro x z
    push_cast
    ring

theorem Rep.diagD (h : Rep p l r v w F) :
    Rep p l (r+2) (diag p p.d p.h v) (20*w)
      (fun x z => ((x.V z)^2+4*z) * F x z) := by
  have a := h.auxD.auxD
  rw [show r+1+1 = r+2 by omega] at a
  refine (a.add (h.upR.z.num 4)).coerce rfl rfl ?_ ?_ ?_
  · rw [diag,sw_add]
  · change 4*(4*w)+4*w ≤ 20*w
    omega
  · intro x z
    push_cast
    ring

#print axioms Rep.sq
#print axioms Rep.diagB
#print axioms Rep.diagD
end D4.Spin.Digits
