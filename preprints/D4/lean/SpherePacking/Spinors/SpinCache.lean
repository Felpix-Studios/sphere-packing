import SpinPairPoly

/-!
# Evaluating the integral recurrence

All smaller products are found by exact keys. A missing nonzero parent
prevents insertion of the row. A successful lookup therefore always
evaluates to the weighted model coefficient, independently of key order.
-/

namespace D4.Spin.Sparse

abbrev Key := ℕ × ℕ × ℕ
abbrev Cache := List (Key × Pair)

noncomputable section

def ok (T : Cache) : Prop :=
  ∀ a b c p, ((a,b,c),p) ∈ T → ∀ x : Coord, x.Legal → ∀ z,
    val x z p = weighted x.A (x.B z) (x.D z) (a+b+c) a b c

variable {T : Cache} {k : ℤ} {n a b c : ℕ} {p : Pair}

theorem lookup_ok (h : ok T) (r : T.lookup (a,b,c) = some p)
    (x : Coord) (hx : x.Legal) (z : ℂ) :
    val x z p = weighted x.A (x.B z) (x.D z) (a+b+c) a b c := by
  obtain ⟨l,u,e,_⟩ := List.lookup_eq_some_iff.mp r
  exact h a b c p (by rw [e];simp) x hx z

end
end D4.Spin.Sparse
