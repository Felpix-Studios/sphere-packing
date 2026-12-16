import PaymentPass

/-!
# Simultaneous nonnegativity of the quartet corrections

Every row uses the same contact, determinant, edge and minor factors.
Nonnegativity is required only for the elementary symmetric functions
present in Tuple.Shape. No statement here presumes that individual
entries of the polynomial arrays have nonnegative coefficients.
-/
namespace D4.Seed
open Six Six.Frac Physical Quartet
noncomputable section

structure Account where
  one : List Frac
  e1 : List Frac
  e2 : List Frac
  e3 : List Frac
  e4 : List Frac
  e5 : List Frac
  e6 : List Frac
  m1 : List Frac
  m2 : List Frac
  m3 : List Frac
  m4 : List Frac
  det : List Frac

namespace Account
structure Good (a : Account) : Prop where
  one : Orbit.All a.one
  e1 : Orbit.All a.e1
  e2 : Orbit.All a.e2
  e3 : Orbit.All a.e3
  e4 : Orbit.All a.e4
  e5 : Orbit.All a.e5
  e6 : Orbit.All a.e6
  m1 : Orbit.All a.m1
  m2 : Orbit.All a.m2
  m3 : Orbit.All a.m3
  m4 : Orbit.All a.m4
  det : Orbit.All a.det

def edges (a : Account) (y : Point) :=
  [y.price a.one,y.price a.e1,y.price a.e2,y.price a.e3,y.price a.e4,y.price a.e5,y.price a.e6]

def faces (a : Account) (y : Point) :=
  [0,y.price a.m1,y.price a.m2,y.price a.m3,y.price a.m4]

def total (a : Account) (c d : ℕ) (s y : Point) :=
  roll (a.edges y) (s.list.map (capSlack ((c:ℝ)/d))) 0 +
  roll (a.faces y) (minors s.x s.y s.z s.u s.v s.t) 0 +
  (0 + det₄ s.x s.y s.z s.u s.v s.t * y.price a.det)

theorem Good.nonneg {a : Account} (g : a.Good) {c d : ℕ} {s : Point} (y : Point)
    (h : s.ok c d) : 0 ≤ a.total c d s y := by
  apply add_nonneg _ (add_nonneg le_rfl (mul_nonneg h.det (y.positive g.det)))
  refine add_nonneg (roll_nonneg ?_ h.edges) (roll_nonneg ?_ h.minors)
  · simp only [edges,List.forall_mem_cons]
    exact ⟨y.positive g.one,y.positive g.e1,y.positive g.e2,y.positive g.e3,
      y.positive g.e4,y.positive g.e5,y.positive g.e6,by simp⟩
  · simp only [faces,List.forall_mem_cons]
    exact ⟨le_rfl,y.positive g.m1,y.positive g.m2,y.positive g.m3,y.positive g.m4,by simp⟩

end Account

#print axioms Account.Good.nonneg
end
end D4.Seed
