import SpinCache

/-!
# Cancelling the signed component before contraction

The polynomial in z retained from the left component is the average of
the two model sections, scaled by (l!)². The result is an identity of
polynomials and hence applies separately to every coefficient in z.
-/

noncomputable section
namespace D4.Spin.Sparse
open Polynomial Finset
open scoped ComplexConjugate

def base (x : Coord) (i : Exp) := x.a^i.a*x.b^i.b*x.c^i.c*x.d^i.d

def asPoly (x : Coord) (p : Poly) : ℂ[X] :=
  (p.map fun u => C ((u.2:ℂ)*base x u.1) * X^u.1.z).sum

theorem asPoly_eval (x : Coord) (p : Poly) (z : ℂ) :
    (asPoly x p).eval z = eval x z p := by
  induction p with
  | nil => simp [asPoly,eval_zero]
  | cons u p ih =>
    have h : asPoly x (u::p) = C ((u.2:ℂ)*base x u.1)*X^u.1.z+asPoly x p := by
      simp [asPoly]
    rw [h,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,ih,eval_cons]
    simp only [base,mono,mul_assoc]

variable {s m : ℕ} {j : Fin (s+1)} {T : Cache} {p : Pair}
variable {a b c d e f g : ℝ}

theorem cached_model (h : ok T) (r : T.lookup (m,s-j.val,j.val) = some p)
    (q : Relations a b c d e f g) (z : ℂ) :
    val (embed a b c d e f g) z p =
      ((m+s).factorial:ℂ)^2 * (slice (feature m j (model a b c d e f g)) (m+s)).eval z := by
  rw [lookup_ok h r _ q.legal,show m+(s-j.val)+j.val=m+s by omega]
  exact weighted_model m j a b c d e f g z

theorem eval_flip (p : Poly) (a b c d e f g : ℝ) (z : ℂ) :
    eval (embed a b c d e f (-g)) z p = eval (embed a b c d e f g) z p := rfl

theorem mirrored (h : ok T) (r : T.lookup (m,s-j.val,j.val) = some p)
    (q : Relations a b c d e f g) :
    C (((m+s).factorial:ℂ)^2) *
      (slice (feature m j (model a b c d e f g)) (m+s) +
       slice (feature m j (model a b c d e f (-g))) (m+s)) =
      C 2 * asPoly (embed a b c d e f g) p.1 := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_C,asPoly_eval,mul_add,← cached_model h r q,← cached_model h r q.flip]
  have sign : (embed a b c d e f (-g)).J = -(embed a b c d e f g).J := by
    simp [embed,Coord.J]
  rw [val,val,sign,eval_flip,eval_flip]
  ring

def contract (m : ℕ) (i : Fin (s+1)) (F : ℂ[X]) : ℂ :=
  ∑ r : Fin (s+1), conj ((refPoly m i).coeff r.val) * F.coeff r.val / dim (diag m r)

theorem contract_slice (m : ℕ) (i : Fin (s+1)) (b : Coef s (2*m+s)) :
    contract m i (slice b (m+s)) = tensor (feature m i refFrame) b :=
  (tensor_diag m i b).symm

theorem contract_add (m : ℕ) (i : Fin (s+1)) (F G : ℂ[X]) :
    contract m i (F+G) = contract m i F + contract m i G := by
  simp only [contract,coeff_add,mul_add,add_div,sum_add_distrib]

theorem contract_scale (m : ℕ) (i : Fin (s+1)) (k : ℂ) (F : ℂ[X]) :
    contract m i (C k * F) = k * contract m i F := by
  simp only [contract,coeff_C_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mirror_score (h : ok T) (r : T.lookup (m,s-j.val,j.val) = some p)
    (q : Relations a b c d e f g) (i : Fin (s+1)) :
    ((m+s).factorial:ℝ)^2 *
      ((rawScore m i j refFrame (model a b c d e f g) +
        rawScore m i j refFrame (model a b c d e f (-g)))/2) =
      factor s (2*m+s) * (contract m i (asPoly (embed a b c d e f g) p.1)).re := by
  have eq := congrArg (contract m i) (mirrored h r q)
  rw [contract_scale,contract_scale,contract_add,contract_slice,contract_slice] at eq
  have real := congrArg Complex.re eq
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.mul_re,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at real
  simp only [rawScore,score]
  linear_combination factor s (2*m+s)/2 * real

#print axioms mirrored
#print axioms mirror_score
end D4.Spin.Sparse
