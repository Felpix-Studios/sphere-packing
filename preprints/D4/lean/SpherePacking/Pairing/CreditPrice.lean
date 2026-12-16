import CreditDebt

/-! # Product price for all elementary slack multipliers -/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Physical
set_option maxHeartbeats 500000

def weight (m : ℕ) (xs : List ℝ) := (xs.map fun x => x + m*gap).prod

lemma choose_step (m i : ℕ) : m.choose (i+1) ≤ m * m.choose i := by
  calc
    _ ≤ m.choose (i+1) * (i+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = m.choose i * (m-i) := Nat.choose_succ_right_eq _ _
    _ ≤ m.choose i * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := Nat.mul_comm _ _

lemma weight_pos (m : ℕ) {xs : List ℝ} (p : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ weight m xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih =>
    exact mul_nonneg (add_nonneg (p x (by simp)) (mul_nonneg (Nat.cast_nonneg m) gap_pos.le))
      (ih fun y h => p y (List.mem_cons_of_mem x h))

lemma price_bound {xs : List ℝ} (p : ∀ x ∈ xs, 0 ≤ x) (m j : ℕ) (r : xs.length ≤ j) :
    elementary (xs++List.replicate m gap) j ≤
      weight m xs * (m.choose (j-xs.length) * gap^(j-xs.length)) := by
  induction xs generalizing j with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.sub_zero,weight,List.map_nil,List.prod_nil,one_mul]
    exact le_of_eq (unit_formula m j)
  | cons x xs ih =>
    cases j with
    | zero => simp at r
    | succ j =>
      rw [List.length_cons] at r
      have hx := p x (by simp)
      have g := fun y hy => p y (List.mem_cons_of_mem x hy)
      have h := ih g j (by omega)
      have h' := ih g (j+1) (by omega)
      rw [show j+1-xs.length=j-xs.length+1 by omega,pow_succ] at h'
      have step : (m.choose (j-xs.length+1):ℝ) ≤ (m:ℝ)*m.choose (j-xs.length) := by
        exact_mod_cast choose_step m (j-xs.length)
      have z := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right step (pow_nonneg gap_pos.le (j-xs.length+1)))
          (weight_pos m g)
      rw [pow_succ] at z
      have hb := h'.trans z
      rw [List.cons_append,elementary,List.length_cons,Nat.add_sub_add_right,
        show weight m (x::xs) = (x+m*gap)*weight m xs by rfl]
      linarith only [hb,mul_le_mul_of_nonneg_left h hx]

def price (xs : List ℝ) (m j : ℕ) :=
  weight m xs * (m.choose (j-xs.length) * gap^(j-xs.length))

theorem high_order {xs ys : List ℝ} (p : ∀ x ∈ xs, 0 ≤ x)
    (h : ∀ x ∈ ys, |x| ≤ gap) (j : ℕ) (r : xs.length ≤ j) :
    -elementary (xs++ys) (j+1) ≤ due ys * price xs (ys.length-1) j :=
  (add_loose p h j).trans (mul_le_mul_of_nonneg_left (price_bound p _ _ r) (due_pos _))

lemma slots (b : Bool) {xs : List ℝ} (h : ∀ x ∈ xs, scaled (mark b) ≤ x) :
    ∃ t : List Slot, t.map Slot.value = xs ∧ high t = if b then xs.length else 0 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp [high]⟩
  | cons x xs ih =>
    obtain ⟨t,g,r⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨⟨b,x,h x (by simp)⟩::t,?_,?_⟩
    · simp [g]
    · rw [high,r,List.length_cons]
      cases b <;> simp [add_comm]

theorem nonnegative {xs ys : List ℝ} (p : ∀ x ∈ xs, gap ≤ x)
    (h : ∀ x ∈ ys, -gap/10 ≤ x) (size : xs.length+ys.length ≤ 6)
    (j : ℕ) (r : j ≤ xs.length) : 0 ≤ elementary (xs++ys) j := by
  obtain ⟨a,ga,ra⟩ := slots true (xs:=xs) (by simpa [mark,scaled,gap] using p)
  obtain ⟨b,gb,_⟩ := slots false (xs:=ys) (by simpa [mark,scaled,gap,neg_div] using h)
  have g : (a++b).map Slot.value = xs++ys := by rw [List.map_append,ga,gb]
  have sz : (a++b).length ≤ 6 := by
    rw [← List.length_map (f:=Slot.value),g,List.length_append]
    exact size
  rw [← g]
  exact low_order j _ sz (by rw [high_append,ra]; simpa using r.trans (Nat.le_add_right _ (high b)))

#print axioms price_bound
#print axioms high_order
#print axioms nonnegative
end D4.Pin.Charge.Quartet
