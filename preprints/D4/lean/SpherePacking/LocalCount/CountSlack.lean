import CountComponents
import CountChange
import CountBasis

/-! Pointwise nonnegativity of all pure, partially symmetric and
    endpoint-dependent three-angle slack sums for the count proof. -/
namespace D4.Formula
open Six Frac

def change₃ (c d b e : ℕ) (p : Frac) :=
  Frac.first (Frac.unit c d (ofInt X0)) (Frac.second (Frac.unit b e (ofInt X1))
    (Frac.third (Frac.unit b e (ofInt X2)) p))

noncomputable section
variable (t x y u v w : ℝ) {c d b e : ℕ}

theorem change₃_eq (hd : 0 < d) (he : 0 < e) (p : Frac) :
    atR t x y u v w (change₃ c d b e p) = atR
      (Short.unit ((c:ℝ)/d) t) (Short.unit ((b:ℝ)/e) x) (Short.unit ((b:ℝ)/e) y) u v w p := by
  simp only [change₃,first_eq,second_eq,third_eq,unit_eq _ _ _ _ _ _ hd,
    unit_eq _ _ _ _ _ _ he,ofInt_eq,eval_X0,eval_X1,eval_X2]

theorem turn {t x y c : ℝ} (h : Block.triangle c c t x y) : Block.triangle c c x y t := by
  obtain ⟨lt,rt,lx,rx,ly,ry,g⟩ := h
  refine ⟨lx,rx,ly,ry,lt,rt,?_⟩
  unfold Physical.det₃ at *
  linarith only [g]

#print axioms change₃_eq
end
end D4.Formula
