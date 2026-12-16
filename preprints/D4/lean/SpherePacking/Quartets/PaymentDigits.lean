import PaymentBase
import CountSeedRead

namespace D4.Seed.Unsigned

inductive Digits (w : ℕ) : List ℝ → ℕ → ℕ → ℕ → ℝ → Prop
  | nil {d b a : ℕ} (h : a ≤ 2*b) : Digits w [] d b a ((a:ℝ)-b)
  | zero {x : ℝ} {xs : List ℝ} {b a : ℕ} (h : a ≤ 2*b) :
      Digits w (x::xs) 0 b a ((a:ℝ)-b)
  | step {x : ℝ} {xs : List ℝ} {d b p q : ℕ} {a c : ℝ}
      (hp : Digits w (x::xs) d b p a) (hq : Digits w xs (d+1) b q c) :
      Digits w (x::xs) (d+1) b (join (bits w (xs.length+1) d) p q) (x*a+c)

variable {w b d p q a k : ℕ} {u v x : ℝ} {z : ℤ} {xs : List ℝ}

theorem join_eq (k p q : ℕ) : join k p q = p + 2^k*q := by
  change p + (q <<< k) = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm]

theorem lo_join (h : p < 2^k) : lo k (join k p q) = p := by
  change _ &&& ((1 <<< k) - 1) = _
  simp [Nat.shiftLeft_eq,join_eq,Nat.mod_eq_of_lt h]

theorem hi_join (h : p < 2^k) : hi k (join k p q) = q := by
  change _ >>> k = _
  rw [Nat.shiftRight_eq_div_pow,join_eq,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

theorem fill_succ (w b n d : ℕ) : fill w b (n+1) (d+1) =
    join (bits w (n+1) d) (fill w b (n+1) d) (fill w b n (d+1)) := by
  simp [fill]

theorem Digits.small (h : Digits w xs d b a u) (hf : Fits w b) :
    a < 2^(bits w xs.length d) := by
  induction h with
  | nil h => simpa [bits,slots] using h.trans_lt hf
  | zero h => simpa [bits,slots] using h.trans_lt hf
  | @step x xs d b p q u v h g hl hr =>
    simp only [List.length_cons] at hl ⊢
    rw [bits_succ,pow_add,join_eq]
    have hh := Nat.mul_le_mul_left (2^bits w (xs.length+1) d) (hr hf)
    rw [Nat.mul_succ] at hh
    have := hl hf
    omega

theorem dec_eq (w b n d a : ℕ) : dec w b n d a = (a:ℤ) - fill w b n d := rfl

theorem dec_join (w b n d p q : ℕ) :
    dec w b (n+1) (d+1) (join (bits w (n+1) d) p q) =
    Seed.join (bits w (n+1) d) (dec w b (n+1) d p) (dec w b n (d+1) q) := by
  simp only [dec_eq]
  rw [fill_succ,join_eq,join_eq,Seed.join_eq]
  push_cast
  ring

theorem Digits.rep (h : Digits w xs d b a u) :
    Rep w xs d b (dec w b xs.length d a) u := by
  induction h with
  | @nil d b a h =>
    have t : ((a:ℤ)-b).natAbs ≤ b := by omega
    simpa [dec_eq,fill] using (Rep.nil (w:=w) (d:=d) t)
  | @zero x xs b a h =>
    have t : ((a:ℤ)-b).natAbs ≤ b := by omega
    simpa [dec_eq,fill] using (Rep.zero (w:=w) (x:=x) (xs:=xs) t)
  | step _ _ h g =>
    simp only [List.length_cons] at h ⊢
    rw [dec_join]
    exact .step h g

theorem lift_exists (h : Rep w xs d b z u) :
    ∃ a, Digits w xs d b a u ∧ dec w b xs.length d a = z := by
  induction h with
  | @nil d b z h =>
    let a := (z+(b:ℤ)).toNat
    have ha : a ≤ 2*b := by dsimp [a]; omega
    have e : (a:ℤ)-b = z := by dsimp [a]; omega
    refine ⟨a,?_,e⟩
    rw [←e,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact .nil ha
  | @zero x xs b z h =>
    let a := (z+(b:ℤ)).toNat
    have ha : a ≤ 2*b := by dsimp [a]; omega
    have e : (a:ℤ)-b = z := by dsimp [a]; omega
    refine ⟨a,?_,e⟩
    rw [←e,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact .zero ha
  | step _ _ hp hq =>
    obtain ⟨p,P,rfl⟩ := hp
    obtain ⟨q,Q,rfl⟩ := hq
    exact ⟨_,.step P Q,dec_join _ _ _ _ _ _⟩

theorem lift (h : Rep w xs d b z u) :
    Digits w xs d b (enc w b xs.length d z) u := by
  obtain ⟨a,ha,rfl⟩ := lift_exists h
  have e : enc w b xs.length d (dec w b xs.length d a) = a := by
    change ((a:ℤ) - _ + _).toNat = a
    rw [sub_add_cancel,Int.toNat_natCast]
  rw [e]
  exact ha
#print axioms lift
#print axioms Digits.rep
end D4.Seed.Unsigned
