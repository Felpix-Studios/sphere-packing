import CreditSwap

/-! # Averaging over the 24 relabelings of a quartet

Average first over the two labels, then choose the third position,
and finally choose the fourth position. The staged expression requires
only six relabelings of a polynomial. -/
namespace D4.S4
open Six Frac D4.Tuple

def avg2 (p : Frac) := (p + s12 p).divide 2
def avg3 (p : Frac) :=
  let a := avg2 p
  let b := s23 a
  (a + b + s12 b).divide 3
def sym4 (p : Frac) :=
  let a := avg3 p
  let b := s34 a
  let c := s23 b
  (a + b + c + s12 c).divide 4

noncomputable section
set_option maxHeartbeats 1300000

lemma avg2_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (avg2 p) =
      (atR x y z u v w p + atR x u v y z w p)/2 := by
  rw [avg2,divide_eq _ _ _ _ _ _ _ (by decide),add_eq,s12_eq]
  norm_num

lemma avg3_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (avg3 p) =
      (atR x y z u v w (avg2 p) + atR y x z u w v (avg2 p) +
       atR u x v y w z (avg2 p))/3 := by
  simp only [avg3,divide_eq _ _ _ _ _ _ _ (by decide : 0 < 3),add_eq,s12_eq,s23_eq]
  norm_num

lemma sym4_eq (x y z u v w : ℝ) (p : Frac) :
    atR x y z u v w (sym4 p) =
      (atR x y z u v w (avg3 p) + atR x z y v u w (avg3 p) +
       atR y z x w u v (avg3 p) + atR u v x w y z (avg3 p))/4 := by
  simp only [sym4,divide_eq _ _ _ _ _ _ _ (by decide : 0 < 4),add_eq,s12_eq,s23_eq,s34_eq]
  norm_num

variable {a : ℝ} {p : Frac}

theorem inv12 (x y z u v w : ℝ) (q : Frac) :
    atR x u v y z w (sym4 q) = atR x y z u v w (sym4 q) := by
  simp only [sym4_eq,avg3_eq,avg2_eq]
  ring

theorem inv23 (x y z u v w : ℝ) (q : Frac) :
    atR y x z u w v (sym4 q) = atR x y z u v w (sym4 q) := by
  simp only [sym4_eq,avg3_eq,avg2_eq]
  ring

theorem inv34 (x y z u v w : ℝ) (q : Frac) :
    atR x z y v u w (sym4 q) = atR x y z u v w (sym4 q) := by
  simp only [sym4_eq,avg3_eq,avg2_eq]
  ring

#print axioms inv12
#print axioms inv23
#print axioms inv34
end
end D4.S4
