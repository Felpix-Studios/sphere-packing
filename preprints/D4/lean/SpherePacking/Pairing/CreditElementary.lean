import CreditShape
import CreditSwap

/-!
# Nonnegative low elementary functions of the old slacks

Slots marked loose have value at least h. Every slot has value at least
-h/10. Lower one slot at a time. The partial derivative is the next
lower elementary function of the remaining slots. Its sign is supplied
by induction on the degree. Only small integer corner values remain.
-/
namespace D4.Pin.Charge.Quartet
open Physical

def intE : List ℤ → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | _::_, 0 => 1
  | x::xs, n+1 => intE xs (n+1) + x * intE xs n

def corner (a b : ℕ) := List.replicate a (10:ℤ) ++ List.replicate b (-1:ℤ)

set_option maxHeartbeats 2000000 in
theorem corner_check : ∀ a b j : Fin 7, a.val + b.val ≤ 6 → j.val ≤ a.val →
    0 ≤ intE (corner a b) j := by
  decide +kernel

noncomputable section

theorem elementary_zero (l : List ℝ) : elementary l 0 = 1 := by
  cases l <;> simp [elementary]


def scaled (x : ℤ) : ℝ := gap/10 * (x:ℝ)

theorem elementary_scaled (xs : List ℤ) (k : ℕ) :
    elementary (xs.map scaled) k = (gap/10)^k * intE xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary,intE]
  | cons x xs ih =>
    cases k with
    | zero => simp [elementary,intE]
    | succ k =>
      simp only [List.map_cons,elementary,intE,ih,scaled,Int.cast_add,Int.cast_mul,pow_succ]
      ring

def mark (hot : Bool) : ℤ := if hot then 10 else -1

structure Slot where
  hot : Bool
  value : ℝ
  ok : scaled (mark hot) ≤ value

def high : List Slot → ℕ
  | [] => 0
  | x::xs => (if x.hot then 1 else 0) + high xs

theorem high_le (xs : List Slot) : high xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [high,List.length_cons]
    split <;> omega

theorem high_append (xs ys : List Slot) : high (xs++ys) = high xs + high ys := by
  induction xs with
  | nil => simp [high]
  | cons x xs ih => simp only [List.cons_append,high,ih,add_assoc]

def Slot.bound (x : Slot) : Slot := ⟨x.hot,scaled (mark x.hot),le_rfl⟩

theorem corner_perm (xs : List Slot) :
    (xs.map (fun t => mark t.hot)).Perm (corner (high xs) (xs.length-high xs)) := by
  induction xs with
  | nil => simp [high,corner]
  | cons x xs ih =>
    have h := high_le xs
    cases b : x.hot
    · rw [List.map_cons,high,b,if_neg (by decide : ¬false=true),zero_add,List.length_cons,
        show xs.length+1-high xs=xs.length-high xs+1 by omega]
      apply (ih.cons _).trans
      unfold corner
      rw [List.replicate_succ]
      exact List.perm_middle.symm
    · rw [List.map_cons,high,b,if_pos rfl,add_comm (1:ℕ),List.length_cons,
        Nat.add_sub_add_right]
      unfold corner
      rw [List.replicate_succ]
      exact ih.cons _

theorem base_sign (xs : List Slot) (k : ℕ) (q : xs.length ≤ 6) (u : k ≤ high xs) :
    0 ≤ elementary ((xs.map Slot.bound).map Slot.value) k := by
  have h := high_le xs
  have b := corner_check ⟨high xs,by omega⟩ ⟨xs.length-high xs,by omega⟩ ⟨k,by omega⟩
    (by dsimp; omega) u
  have p := (corner_perm xs).map scaled
  rw [List.map_map] at p
  rw [List.map_map]
  change 0 ≤ elementary (xs.map (scaled ∘ fun t => mark t.hot)) k
  rw [S4.elem_perm p,elementary_scaled]
  exact mul_nonneg (pow_nonneg (by norm_num [gap]) _) (by exact_mod_cast b)

def Good (j : ℕ) := ∀ xs : List Slot, xs.length ≤ 6 → j ≤ high xs →
    0 ≤ elementary (xs.map Slot.value) j

theorem lower_one {j : ℕ} (g : Good j) (xs ys : List Slot)
    (q : xs.length+ys.length ≤ 6) (k : j+1 ≤ high xs+high ys) :
    elementary ((xs.map Slot.bound ++ ys).map Slot.value) (j+1) ≤
      elementary ((xs ++ ys).map Slot.value) (j+1) := by
  induction xs generalizing ys with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons] at q
    rw [high] at k
    have h₁ := ih (x.bound::ys) (by simp only [List.length_cons]; omega)
      (by simp only [high,Slot.bound]; rw [← add_assoc,add_comm (high xs)]; exact k)
    have h₂ := g (xs++ys) (by rw [List.length_append]; omega) (by rw [high_append]; split at k <;> omega)
    have move (zs : List Slot) :
        elementary ((zs ++ x.bound::ys).map Slot.value) (j+1) =
        elementary ((x.bound::(zs++ys)).map Slot.value) (j+1) :=
      S4.elem_perm (List.perm_middle.map Slot.value) _
    rw [move,move] at h₁
    rw [List.map_cons,List.cons_append,List.cons_append]
    apply h₁.trans
    rw [List.map_cons,List.map_cons,elementary,elementary]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right x.ok h₂)

theorem low_order (j : ℕ) : Good j := by
  induction j with
  | zero =>
    intro xs q k
    rw [elementary_zero]
    exact zero_le_one
  | succ j ih =>
    intro xs q k
    have h := lower_one ih xs [] (by simpa using q) (by simpa [high] using k)
    rw [List.append_nil,List.append_nil] at h
    exact (base_sign xs _ q k).trans h

#print axioms corner_check
#print axioms low_order
end
end D4.Pin.Charge.Quartet
