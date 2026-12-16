import CountGramDigits

/-! Soundness of the packed row certificate for symmetric integer matrices.
The factor is arbitrary. Subtracting its product leaves a symmetric
diagonally dominant matrix with nonnegative diagonal. -/
namespace D4.Gram
open Finset

lemma block_iff (p : Params) (G : List Nat) (Z : List Root) (i k : Nat) :
    block p G Z i k = true ↔ ∀ j < k, row p G Z (i+j) = true := by
  induction k generalizing i with
  | zero => simp [block]
  | succ k ih =>
    rw [block,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨r,s⟩ (_|j) hj
      · exact r
      · rw [show i+(j+1) = i+1+j by omega]
        exact s j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      refine ⟨h 0 (by omega),fun j hj => ?_⟩
      change row p G Z (i+1+j) = true
      rw [show i+1+j = i+(j+1) by omega]
      exact h (j+1) (by omega)

lemma join {p : Params} {G : List Nat} {Z : List Root} {i k m : Nat}
    (a : block p G Z i k = true) (b : block p G Z (i+k) m = true) :
    block p G Z i (k+m) = true := by
  rw [block_iff] at *
  intro j hj
  by_cases h : j < k
  · exact a j h
  · rw [show i+j = i+k+(j-k) by omega]
    exact b _ (by omega)

private lemma cost_eq (p : Params) (g : Nat) (a : Root) (j : Nat) (Z : List Root) :
    cost p g a j Z = ∑ k ∈ range Z.length,
      absDiff (pos p g a (getZ Z k) (j+k)) (neg p a (getZ Z k)) := by
  induction Z generalizing j with
  | nil => simp [cost]
  | cons z zs ih =>
    rw [cost,List.length_cons,sum_range_succ',ih]
    change _ + (∑ k ∈ range zs.length,
      absDiff (pos p g a (getZ zs k) (j+1+k)) (neg p a (getZ zs k))) = _
    simp only [getZ,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show j+1+k = j+(k+1) by omega]

private lemma sym_eq (w i g j : Nat) (G : List Nat)
    (h : sym w i g j G = true) (k : Nat) (hk : k < G.length) :
    read w g (j+k) = read w (getG G k) i := by
  induction G generalizing j k with
  | nil => simp at hk
  | cons a l ih =>
    rw [sym,Bool.and_eq_true,Nat.beq_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [show j+(k+1) = j+1+k by omega]
      apply ih _ h.2
      simpa using hk

private lemma absDiff_eq (x y : Nat) : (absDiff x y : ℝ) = |(x : ℝ) - y| := by
  change (((x-y)+(y-x) : Nat) : ℝ) = _
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private lemma mean (p : Params) (a b : Root) (n : 0 < p.n)
    (hb : p.n*p.n*(p.cap*p.cap) < p.base) (f g : Nat → Nat)
    (hf : ∀ i < p.n, f i < p.cap) (hg : ∀ i < p.n, g i < p.cap)
    (ha : a.f = ∑ i ∈ range p.n, f i * p.base ^ i)
    (hr : b.r = ∑ i ∈ range p.n, g i * p.base ^ (p.n-1-i)) :
    middle p a b = ∑ i ∈ range p.n, f i*g i := by
  change ((a.f * b.r) >>> (p.q*(p.n-1))) % p.base = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul,← base_formula,ha,hr]
  exact packed_dot _ _ _ _ _ n hb hf hg

lemma psd {p : Params} {G : List Nat} {Z : List Root}
    (sz : p.size G Z = true) (ok : block p G Z 0 p.n = true) :
    Zonal.PSD (range p.n) (fun i j => (entry p.w G i j : ℝ)) := by
  simp only [Params.size,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at sz
  rcases sz with ⟨⟨⟨⟨gl,zl⟩,hn⟩,hc⟩,hb⟩
  rw [block_iff] at ok
  simp only [zero_add,row,Bool.and_eq_true,Nat.ble_eq] at ok
  let z := getZ Z
  let g := getG G
  have roots (i : Nat) (hi : i < p.n) := digits_repr p p.n (z i).f (z i).r (z i).s (ok i hi).1.1
  choose! f valid front back sums using roots
  let L := fun i k => (f i k : ℝ) - p.bias
  let B := fun i j => ∑ k ∈ range p.n, L i k * L j k
  let E := fun i j => (p.c : ℝ) * (entry p.w G i j : ℝ) - B i j
  have fields (i j : Nat) (hi : i < p.n) (hj : j < p.n) :
      read p.w (g i) j = read p.w (g j) i := by
    simpa [g] using sym_eq p.w i (g i) 0 G (ok i hi).1.2 j (by omega)
  have val (i j : Nat) : (entry p.w G i j : ℝ) =
      (read p.w (g i) j : ℝ) - (↑(1 <<< p.w : Nat) : ℝ) := by
    unfold entry
    change (↑(((↑(read p.w (g i) j) : Int) - ↑(1 <<< p.w : Nat)) : Int) : ℝ) = _
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have eq (i j : Nat) (hi : i < p.n) (hj : j < p.n) :
      E i j = (pos p (g i) (z i) (z j) j : ℝ) - (neg p (z i) (z j) : ℝ) := by
    have d := mean p (z i) (z j) hn hb (f i) (f j) (valid i hi) (valid j hj) (front i hi) (back j hj)
    have h : B i j =
        (∑ k ∈ range p.n, (f i k : ℝ) * (f j k : ℝ)) -
        (∑ k ∈ range p.n, (f i k : ℝ)) * p.bias -
        (↑p.bias:ℝ) * (∑ k ∈ range p.n, (f j k : ℝ)) +
        p.n * ((↑p.bias:ℝ) * p.bias) := by
      rw [show (p.n:ℝ)*((↑p.bias:ℝ)*p.bias) = ∑ _ ∈ range p.n, ((↑p.bias:ℝ)*p.bias) by simp]
      rw [sum_mul,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun k _ => by unfold L; ring
    change (p.c:ℝ) * (entry p.w G i j : ℝ) - B i j =
      ((↑(p.c * read p.w (g i) j + p.bias * ((z i).s + (z j).s)) : ℝ)) -
      ((↑(p.c * (1 <<< p.w) + p.n * (p.bias*p.bias) + middle p (z i) (z j)) : ℝ))
    rw [val,h,d,sums i hi,sums j hj]
    push_cast
    ring
  have es : ∀ i ∈ range p.n, ∀ j ∈ range p.n, E i j = E j i := by
    intro i hi j hj
    have e : B i j = B j i := sum_congr rfl fun k _ => mul_comm _ _
    unfold E
    rw [e,val,val,fields i j (mem_range.mp hi) (mem_range.mp hj)]
  have dom : ∀ i ∈ range p.n, 0 ≤ ∑ j ∈ range p.n, Dominance.charge E i j := by
    intro i hi
    have il := mem_range.mp hi
    have le : (cost p (g i) (z i) 0 Z : ℝ) + 2*(neg p (z i) (z i) : ℝ) ≤
        2*(pos p (g i) (z i) (z i) i : ℝ) := by
      exact_mod_cast (show cost p (g i) (z i) 0 Z + 2*neg p (z i) (z i) ≤
        2*pos p (g i) (z i) (z i) i from (ok i il).2)
    have diag : 0 ≤ E i i := by
      rw [eq i i il il]
      linarith only [le,Nat.cast_nonneg (α:=ℝ) (cost p (g i) (z i) 0 Z)]
    have total : ∑ j ∈ range p.n, Dominance.charge E i j =
        2*E i i - (cost p (g i) (z i) 0 Z : ℝ) := by
      rw [cost_eq,zl,Nat.cast_sum,
        show 2*E i i = ∑ j ∈ range p.n, if i=j then 2*E i i else 0 by simp [hi],
        ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [zero_add,absDiff_eq,← eq i j il (mem_range.mp hj)]
      by_cases e : i = j
      · subst j
        rw [Dominance.charge,if_pos rfl,if_pos rfl,abs_of_nonneg diag]
        ring
      · simp [Dominance.charge,e]
    rw [total,eq i i il il]
    linarith only [le]
  apply Dominance.scaled (show (0:ℝ) < p.c by exact_mod_cast hc)
    (Zonal.PSD.factor (range p.n) L) (Dominance.psd es dom)
  intro i _ j _
  change _ = B i j + E i j
  unfold E
  ring

#print axioms psd
end D4.Gram
