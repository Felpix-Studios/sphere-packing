import CreditSum
import CountEndpoint

/-!
# Ten closed boxes for the three-edge charge

The only nonsmooth terms remaining after the face cancellation are one
surcharge at each end. Every endpoint has matching formulas on adjoining
intervals. The orientation lemma uses symmetry of the polynomial part
alone, so no symmetry of an unchecked matrix is assumed.
-/
namespace D4.Pin.Charge.Panel

abbrev Part := Fin 3

def lo (i : Part) : ℤ := if i = 0 then -40000 else if i = 1 then -39600 else 20000
def hi (i : Part) : ℤ := if i = 0 then -39600 else if i = 1 then 20000 else 20001

noncomputable section
def Inside (i : Part) (x : ℝ) : Prop := ↑(lo i)/40000 ≤ x ∧ x ≤ ↑(hi i)/40000
def penalty (x : ℝ) := q * credit x + max 0 (x-1/2)
def linear (i : Part) (x : ℝ) : ℝ :=
  if i = 0 then q * (1-100*(1+x)) else if i = 1 then 0 else x-1/2

theorem covered (x : ℝ) (l : -1 ≤ x) (h : x ≤ upper) : ∃ i : Part, Inside i x := by
  unfold upper at h
  by_cases b : x ≤ -99/100
  · refine ⟨0,?_⟩
    norm_num [Inside,lo,hi] <;> constructor <;> linarith
  by_cases c : x ≤ 1/2
  · refine ⟨1,?_⟩
    norm_num [Inside,lo,hi] <;> constructor <;> linarith
  · refine ⟨2,?_⟩
    norm_num [Inside,lo,hi,show (2:Part) ≠ 0 by decide,show (2:Part) ≠ 1 by decide] <;> constructor <;> linarith

theorem linear_eq {i : Part} {x : ℝ} (h : Inside i x) :
    linear i x = penalty x := by
  rcases h with ⟨l,u⟩
  unfold penalty credit
  fin_cases i <;> norm_num [linear,lo,hi] at l u ⊢
  · rw [max_eq_right (by linarith),max_eq_left (by linarith),add_zero]
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),mul_zero,add_zero]
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),mul_zero,zero_add]

def Bound (F : ℝ → ℝ → ℝ → ℝ) (i j k : Part) :=
  ∀ x y z : ℝ, Inside i x → Inside j y → Inside k z → 0 ≤ Physical.det₃ x y z →
    F x y z - linear i x - linear j y - linear k z ≤ fee3

variable {F : ℝ → ℝ → ℝ → ℝ} {i j k : Part}

theorem swap12 (s : ∀ x y z, F x y z = F y x z) (h : Bound F j i k) :
    Bound F i j k := by
  intro x y z a b c d
  have e : Physical.det₃ y x z = Physical.det₃ x y z := by unfold Physical.det₃; ring
  have m := h y x z b a c (e.symm ▸ d)
  rw [s]
  linarith only [m]

theorem swap23 (s : ∀ x y z, F x y z = F x z y) (h : Bound F i k j) :
    Bound F i j k := by
  intro x y z a b c d
  have e : Physical.det₃ x z y = Physical.det₃ x y z := by unfold Physical.det₃; ring
  have m := h x z y a c b (e.symm ▸ d)
  rw [s]
  linarith only [m]

theorem unordered (s : ∀ x y z, F x y z = F y x z) (t : ∀ x y z, F x y z = F x z y)
    (h : ∀ i j k, i ≤ j → j ≤ k → Bound F i j k) : Bound F i j k := by
  have g (a b c : Part) (ab : a ≤ b) : Bound F a b c := by
    rcases le_total b c with bc|cb
    · exact h a b c ab bc
    rcases le_total a c with ac|ca
    · exact swap23 t (h a c b ac cb)
    · exact swap23 t (swap12 s (h c a b ca ab))
  rcases le_total i j with ij|ji
  · exact g i j k ij
  · exact swap12 s (g j i k ji)

theorem reduce (s : ∀ x y z, F x y z = F y x z) (t : ∀ x y z, F x y z = F x z y)
    (h : ∀ i j k, i ≤ j → j ≤ k → Bound F i j k)
    {x y z : ℝ} (r : Block.triangle upper upper x y z) :
    F x y z - penalty x - penalty y - penalty z ≤ fee3 := by
  obtain ⟨lx,hx,ly,hy,lz,hz,d⟩ := r
  obtain ⟨i,xi⟩ := covered x lx hx
  obtain ⟨j,yj⟩ := covered y ly hy
  obtain ⟨k,zk⟩ := covered z lz hz
  rw [← linear_eq xi,← linear_eq yj,← linear_eq zk]
  exact unordered s t h _ _ _ xi yj zk d

#print axioms reduce
end
end D4.Pin.Charge.Panel
