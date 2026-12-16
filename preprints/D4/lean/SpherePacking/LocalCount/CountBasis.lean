import CountRational
import CountBank

/-! Executable exact Chebyshev and three-dimensional zonal recurrences.
    The latter are homogeneous in the squared transverse product. -/
namespace D4.Six.Frac
open Finset

def recur (x y : Frac) : ℕ → Frac × Frac
  | 0 => (1,y)
  | n+1 =>
    let r := recur x y n
    (r.2,(times 2 x)*r.2-r.1)

def cheb (x : Frac) (n : ℕ) := (recur x x n).1
def entry (g : Array ℤ) (i j : ℕ) :=
  const (Table.get g i j) (2^192)

def form (n : ℕ) (g : Array ℤ) (u v : ℕ → Frac) :=
  total n (fun i => total n (fun j => (u i)*(v j)*(entry g i j)))

def unit (c d : ℕ) (t : Frac) := (times ↑(2*d) (t+1)).divide (c+d) - 1

noncomputable section
variable (u v a b c d : ℝ)

theorem cheb_eq (x : Frac) (n : ℕ) : atR u v a b c d (cheb x n) = Short.T n (atR u v a b c d x) := by
  have H : atR u v a b c d (recur x x n).1 = Short.T n (atR u v a b c d x) ∧
      atR u v a b c d (recur x x n).2 = Short.T (n+1) (atR u v a b c d x) := by
    induction n with
    | zero => simp [recur,num_eq,Short.T_zero,Short.T_one]
    | succ n ih =>
      rw [recur]
      simp only [sub_eq,mul_eq,times_eq,Int.cast_ofNat,ih.1,ih.2,Short.T_step,and_self]
  exact H.1

theorem entry_eq (g : Array ℤ) (i j : ℕ) :
    atR u v a b c d (entry g i j) = Table.value Block.den g i j := by
  rw [entry,const_eq _ _ _ _ _ _ _ _ (by decide : 0 < (2:ℕ)^192),Table.value]
  norm_num [Block.den]

theorem form_eq (n : ℕ) (g : Array ℤ) (x y : ℕ → Frac) :
    atR u v a b c d (form n g x y) =
    Block.form n g (fun i => atR u v a b c d (x i)) (fun i => atR u v a b c d (y i)) := by
  simp only [form,total_eq,mul_eq,entry_eq,Block.form]

theorem unit_eq {m n : ℕ} (h : 0 < n) (t : Frac) :
    atR u v a b c d (unit m n t) = Short.unit ((m:ℝ)/n) (atR u v a b c d t) := by
  rw [unit,sub_eq,divide_eq _ _ _ _ _ _ _ (show 0 < m+n by omega),times_eq,add_eq,num_eq,Short.unit]
  push_cast
  have pos : 0 < (n:ℝ) := by exact_mod_cast h
  rw [show (m:ℝ)/n+1 = (m+n)/n by field_simp,div_div_eq_mul_div]
  ring

#print axioms cheb_eq
end
end D4.Six.Frac
