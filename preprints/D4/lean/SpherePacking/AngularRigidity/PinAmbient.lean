import PinChecks

/-!
# Ambient columns of the finite tangent identity

Associate a real unit root to each of the 24 integer labels. The last
coordinate of each coefficient vector is the radial charge. The leading
four coordinates are the unnormalized tangent displacement.
Paper: the tangent inequality, `pair:tangent`.
-/

noncomputable section
namespace D4.Pin.Finite
open D4.Rigidity Finset
open scoped RealInnerProductSpace

def root (i : I) : E := WithLp.toLp 2 fun a => (coord i a : ℝ)
def unitRoot (i : I) : E := (Real.sqrt 2 / 2) • root i

lemma dot_real (x y : E) : ⟪x,y⟫ = ∑ a : C, x a * y a := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => by simp [mul_comm]

lemma root_dot (i j : I) : ⟪root i,root j⟫ = (dot i j : ℝ) := by
  rw [dot_real,Fin.sum_univ_four]
  unfold dot
  push_cast
  rfl

lemma unit_dot (i j : I) : ⟪unitRoot i,unitRoot j⟫ = (dot i j : ℝ)/2 := by
  rw [unitRoot,unitRoot,real_inner_smul_left,real_inner_smul_right,root_dot]
  ring_nf
  rw [sqrt2_sq]
  ring

lemma unit_norm (i : I) : ‖unitRoot i‖ = 1 := by
  have he := unit_dot i i
  rw [length_two,real_inner_self_eq_norm_sq] at he
  norm_num at he
  exact he.resolve_right (by linarith [norm_nonneg (unitRoot i)])

lemma unit_scaled (i : I) : (2:ℝ) • unitRoot i ∈ scaledD4 := by
  refine ⟨coord i,?_,?_⟩
  · rw [Fin.sum_univ_four,Int.even_iff]
    exact even_sum i
  intro a
  change 2 * (Real.sqrt 2 / 2 * (coord i a : ℝ)) = _
  ring

lemma unit_injective : Function.Injective unitRoot := by
  intro i j he
  apply distinct
  have h1 := unit_dot i j
  rw [he,real_inner_self_eq_norm_sq,unit_norm] at h1
  exact_mod_cast (show (dot i j : ℝ) = 2 by linarith)

def extend (p : E) (e : ℝ) (a : A) : ℝ :=
  if ha : a.val < 4 then p ⟨a.val,ha⟩ else e

lemma extend_cast (p : E) (e : ℝ) (a : C) : extend p e a.castSucc = p a :=
  dif_pos a.isLt
lemma extend_last (p : E) (e : ℝ) : extend p e (Fin.last 4) = e := rfl

def value (i : I) (h : H) (p : E) (e : ℝ) :=
  ∑ a : A, (col i h a : ℝ) * extend p e a

lemma col_cast (i : I) (h : H) (a : C) :
    col i h a.castSucc = dot i (near i h) * coord i a - 2 * coord (near i h) a :=
  dif_pos a.isLt

lemma col_last (i : I) (h : H) : col i h (Fin.last 4) = 2 := rfl

lemma value_eq (i : I) (h : H) (p : E) (e : ℝ) (hp : ⟪root i,p⟫ = 0) :
    value i h p e = 2 * (e - ⟪root (near i h),p⟫) := by
  rw [value,Fin.sum_univ_castSucc,col_last,extend_last]
  simp_rw [col_cast,extend_cast]
  push_cast
  have hr (j : I) : ⟪root j,p⟫ = ∑ a : C, (coord j a : ℝ) * p a := dot_real _ _
  rw [hr] at hp ⊢
  simp_rw [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hp]
  ring

#print axioms block_ok
#print axioms reverse_ok
#print axioms edge_ok
#print axioms value_eq
end D4.Pin.Finite
