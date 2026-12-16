import SpinSeries
import SpinTransform

/-! Transport a series through a linear transformation on angular
monomials with a uniform bound on the coefficient norm. -/
namespace D4.Kernel.Pack
set_option maxHeartbeats 1200000

variable {w b c m : ℕ} {u v x y : ℝ} {F G : ℕ → ℝ} {p q : Grid}

theorem Series.split (h : Series w u v F (p++q) b x) :
    ∃ d e a t, d+e ≤ b ∧ x=a+t ∧ Series w u v F p d a ∧ Series w u v F q e t := by
  induction p generalizing b x with
  | nil => exact ⟨0,b,0,x,by omega,by simp,.nil _,h⟩
  | cons u p ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons k g l f z r s p hb ht he =>
      obtain ⟨d,e,a,t,hc,eq,ha,hq⟩ := ih ht
      exact ⟨g+d,e,r*F k+a,t,by omega,by rw [eq,add_assoc],.cons hb ha (le_refl _),hq⟩

def Preserves (w : ℕ) (u v : ℝ) (F G : ℕ → ℝ) (m : ℕ) (T : ℕ × ℤ → Grid) : Prop :=
  ∀ (k : ℕ) (z : ℤ) (b : ℕ) (x : ℝ), k/4096+k/256%16+k/16%16+k%16 ≤ 14 →
    Rad w u v 8 8 b z x → Series w u v G (T (k,z)) (b*m) (x*F k)

variable {T : ℕ × ℤ → Grid}

theorem Series.push_collect (h : Series w u v F p b x) (a : small p = true)
    (t : Preserves w u v F G m T) :
    Series w u v G (Pack.collect T p) (b*m) x := by
  induction h with
  | nil => exact .nil _
  | cons g _ l ih =>
    simp only [small,List.all_cons,Bool.and_eq_true,Nat.ble_eq] at a
    exact ((t _ _ _ _ a.1 g).plus (ih a.2)).inc (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ l)

theorem Series.push_gather (h : Series w u v F p b x) (a : small p = true)
    (t : Preserves w u v F G m T) (n : ℕ) :
    Series w u v G (Pack.gather T n p) (b*m) x := by
  induction n generalizing p b x with
  | zero => exact h.push_collect a t
  | succ n ih =>
    match p with
    | [] =>
      cases h
      exact .nil _
    | [(k,z)] =>
      cases h with
      | cons g h l =>
        cases h
        simp only [small,List.all_cons,Bool.and_eq_true,Nat.ble_eq] at a
        rw [Pack.gather,add_zero]
        exact (t _ _ _ _ a.1 g).inc (Nat.mul_le_mul_right _ (by omega))
    | u::v::s =>
      let p := u::v::s
      let k := p.length / 2
      have eq := List.take_append_drop k (u::v::s)
      rw [← eq] at h a
      obtain ⟨d,e,r,z,hl,rfl,f,g⟩ := h.split
      simp only [small,List.all_append,Bool.and_eq_true] at a
      rw [Pack.gather]
      exact ((ih f a.1).plus (ih g a.2)).inc
        (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hl)

theorem Series.push (h : Series w u v F p b x) (a : small p = true)
    (t : Preserves w u v F G m T) :
    Series w u v G (Pack.parts T p) (b*m) x := h.push_gather a t _

#print axioms Series.push
end D4.Kernel.Pack
