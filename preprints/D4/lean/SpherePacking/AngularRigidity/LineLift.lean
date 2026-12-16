import LineDebt

/-! # The nine coordinates of the traceless symmetric square
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

abbrev Nine := Fin 9
def lift (x : E) : Nine → ℝ :=
  ![(x 0)^2 + (x 1)^2 - (x 2)^2 - (x 3)^2,
    (x 0)^2 - (x 1)^2 + (x 2)^2 - (x 3)^2,
    (x 0)^2 - (x 1)^2 - (x 2)^2 + (x 3)^2,
    2*Real.sqrt 2*x 0*x 1, 2*Real.sqrt 2*x 0*x 2, 2*Real.sqrt 2*x 0*x 3,
    2*Real.sqrt 2*x 1*x 2, 2*Real.sqrt 2*x 1*x 3, 2*Real.sqrt 2*x 2*x 3]

lemma lift_formula (x y : E) :
    (∑ k, lift x k * lift y k) = 4*⟪x,y⟫^2 - ‖x‖^2 * ‖y‖^2 := by
  rw [Finite.dot_real,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  norm_num [lift, Fin.last]
  ring_nf
  rw [sqrt2_sq]
  ring

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

def G (v : ι → E) (i j : ι) := (if i=j then 3 else 0) - entry v i j

lemma entry_diag (v : ι → E) (i : ι) : entry v i i = 0 := by simp [entry]
lemma entry_symm (v : ι → E) (i j : ι) : entry v i j = entry v j i := by
  by_cases e : i=j
  · rw [e]
  simp [entry,e,Ne.symm e,real_inner_comm (v j) (v i)]

lemma entry_top (v : ι → E) (i j : ι) : entry v i j ≤ 1 := by
  rw [entry]
  split <;> nlinarith [sq_nonneg ⟪v i,v j⟫]

lemma G_diag (v : ι → E) (i : ι) : G v i i = 3 := by simp [G,entry_diag]

lemma G_symm (v : ι → E) (i j : ι) : G v i j = G v j i := by
  rw [G,G,entry_symm]
  split_ifs <;> simp_all

lemma Lines.gram (h : Lines L v m a d) (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ L) :
    G v i j = ∑ k, lift (v i) k * lift (v j) k := by
  rw [lift_formula,h.unit i hi,h.unit j hj]
  by_cases e : i=j
  · subst j
    rw [G_diag,real_inner_self_eq_norm_sq,h.unit i hi]
    norm_num
  rw [G,entry,if_neg e,if_neg e]
  ring

def rowSum (L : Finset ι) (v : ι → E) (k : Nine) := ∑ i ∈ L, lift (v i) k

def Y (L : Finset ι) (v : ι → E) := 36 - double L (entry v)
def H (L : Finset ι) (v : ι → E) := double L (fun i j => entry v i j ^ 2) - 36

lemma Lines.rows_total (h : Lines L v m a d) :
    (∑ k : Nine, rowSum L v k ^ 2) = Y L v := by
  have he := double_eq h.gram
  have hd (i : ι) (hi : i ∈ L) : ∑ j ∈ L, G v i j =
      3 - ∑ j ∈ L, entry v i j := by
    simp only [G,sum_sub_distrib,sum_ite_eq,if_pos hi]
  have hs : double L (G v) = Y L v := by
    rw [double,sum_congr rfl hd,sum_sub_distrib,sum_const,h.card,Y,double]
    norm_num
  rw [← hs,he,double]
  simp only [rowSum,sq,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm ..

lemma Lines.Y_nonneg (h : Lines L v m a d) : 0 ≤ Y L v := by
  rw [← h.rows_total]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma Lines.row_bound (h : Lines L v m a d) {i : ι} (hi : i ∈ L) :
    (3 - ∑ j ∈ L, entry v i j)^2 ≤ 3 * Y L v := by
  have he : (∑ k, lift (v i) k * rowSum L v k) = 3 - ∑ j ∈ L, entry v i j := by
    simp only [rowSum,mul_sum]
    rw [sum_comm]
    trans ∑ j ∈ L, G v i j
    · exact sum_congr rfl fun j hj => (h.gram i hi j hj).symm
    simp only [G,sum_sub_distrib,sum_ite_eq,if_pos hi]
  have hl : ∑ k, (lift (v i) k)^2 = 3 := by
    simp only [sq, ← h.gram i hi i hi,G_diag]
  rw [← he, ← h.rows_total, ← hl]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

#print axioms Lines.row_bound
end D4.Pin
