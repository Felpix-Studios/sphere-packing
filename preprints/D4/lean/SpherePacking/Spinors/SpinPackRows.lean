import SpinTransform

/-! Exact norm and evaluation of the integer rows for one angular change. -/
namespace D4.Kernel.Pack
set_option maxHeartbeats 1200000

def mass : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs + mass cs

theorem step_length (s c : ℤ) (l : List ℤ) : (step s c l).length = l.length+1 := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp [step,ih]

theorem step_mass {s : ℤ} (h : s.natAbs=1) (c : ℤ) (l : List ℤ) :
    mass (step s c l) ≤ c.natAbs + 2*mass l := by
  induction l generalizing c with
  | nil => simp [mass,step]
  | cons a l ih =>
    have g := Int.natAbs_add_le c (s*a)
    rw [Int.natAbs_mul,h,one_mul] at g
    simp only [step,mass]
    change (c+s*a).natAbs + mass (step s a l) ≤ _
    have := ih a
    omega

noncomputable section

def valueAt (x y : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | n, c::cs => (c:ℝ)*y^n + x * valueAt x y (n-1) cs

theorem step_value (s : ℤ) (x y : ℝ) (c : ℤ) (l : List ℤ) :
    valueAt x y l.length (step s c l) =
      (c:ℝ)*y^l.length + (x+(s:ℝ)*y)*valueAt x y (l.length-1) l := by
  induction l generalizing c with
  | nil => simp [valueAt,step]
  | cons a l ih =>
    simp only [step,List.length_cons,valueAt,Nat.add_sub_cancel,ih]
    change ((↑(c+s*a):ℝ)*_+_) = _
    rw [Int.cast_add,Int.cast_mul,pow_succ]
    ring

theorem line_length (s : ℤ) (n : ℕ) (l : List ℤ) :
    (line s n l).length = l.length+n := by
  induction n <;> simp [line,step_length, *,add_assoc]

theorem line_mass {s : ℤ} (h : s.natAbs=1) (n : ℕ) (l : List ℤ) :
    mass (line s n l) ≤ 2^n*mass l := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [line,pow_succ,mul_comm (2^n),mul_assoc]
    exact (step_mass h 0 _).trans (by simpa using Nat.mul_le_mul_left 2 ih)

theorem line_value (s : ℤ) (x y : ℝ) (n d : ℕ) (l : List ℤ) (h : l.length=d+1) :
    valueAt x y (d+n) (line s n l) = (x+(s:ℝ)*y)^n * valueAt x y d l := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have t := step_value s x y 0 (line s n l)
    rw [line_length,h,show d+1+n=d+(n+1) by omega,
      show d+(n+1)-1=d+n by omega,ih] at t
    rw [line,t,pow_succ]
    ring

theorem rows_length (a b : ℕ) : (rows a b).length = a+b+1 := by
  simp only [rows,line_length,List.length_cons,List.length_nil]
  omega

theorem rows_mass (a b : ℕ) : mass (rows a b) ≤ 2^(a+b) := by
  rw [rows,pow_add]
  exact (line_mass (s:=1) (by decide) _ _).trans
    (Nat.mul_le_mul_left _ (by simpa [mass] using line_mass (s:=-1) (by decide) b [1]))

theorem rows_value (x y : ℝ) (a b : ℕ) :
    valueAt x y (a+b) (rows a b) = (x+y)^a * (x-y)^b := by
  have t := line_value 1 x y a b (line (-1) b [1]) (by simp [line_length,add_comm])
  have z := line_value (-1) x y b 0 [1] rfl
  rw [zero_add] at z
  rw [rows,add_comm a,t,z]
  simp [valueAt,sub_eq_add_neg]

#print axioms rows_mass
#print axioms rows_value
end
end D4.Kernel.Pack
