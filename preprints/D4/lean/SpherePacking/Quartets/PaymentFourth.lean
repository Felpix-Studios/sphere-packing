import PaymentPortfolio
import CountComponents

/-! Connect the price bound and the positive Gram representatives to the
physical quartet inequality. Only this step needs the spin expansion. -/
namespace D4.Seed
open Six Six.Frac Physical Quartet
noncomputable section

theorem fourth_of_account {c d r m A B : ℕ} {l : ℤ} {p : Six.Poly} {f : Frac}
    {a : Account} {L : List Packed.Spin} {cap fee : ℝ}
    (eq : p = Kernel.expand L false false)
    (good : a.Good)
    (paid : ∀ x : Point, x.ok c d →
      x.atP (Formula.kfour p) - x.atP (Formula.faces f) +
      a.total c d x (x.image l r m) / (24 * (2:ℝ)^304) ≤ (A:ℝ)/B)
    (hc : (c:ℝ)/d = cap) (hf : (A:ℝ)/B ≤ fee) :
    Tuple.Fourth (L.map Packed.Spin.part) Spin.Sparse.table14 cap (Formula.face f) fee := by
  rw [←hc]
  intro x y z u v t h
  let X : Point := ⟨x,y,z,u,v,t⟩
  have H := paid X h
  have H₀ := div_nonneg (good.nonneg (X.image l r m) (s:=X) h)
    (show 0 ≤ 24 * (2:ℝ)^304 by positivity)
  have H₁ := (le_add_of_nonneg_right H₀).trans (H.trans hf)
  simp only [X,Point.atP,Formula.kfour_eq _ _ _ _ _ _ eq,Formula.faces_eq] at H₁
  exact H₁

#print axioms fourth_of_account
end
end D4.Seed
