import PaymentDigits
namespace D4.Seed
namespace Unsigned

variable {w b d : ℕ} {a c : ℕ} {x y u v : ℝ} {xs : List ℝ}

lemma bits_zero (w n : ℕ) : bits w (n+1) 0 = w := by simp [bits, slots]

theorem weave_rep (hf : Fits w b)
    (ha : Digits w (y::x::xs) d b a u) (hc : Digits w (y::xs) (d+1) b c v) :
    Digits w (y::x::xs) (d+1) b (weave w xs.length d a c) (x*u+v) := by
  induction d generalizing a c u v with
  | zero =>
    cases ha with
    | zero za =>
      cases hc with
      | step left right =>
        have h := left.small hf
        simp only [List.length_cons,bits_zero] at h
        rw [weave,bits_zero,lo_join h,hi_join h]
        cases left with
        | zero zp =>
          have e := Digits.step (x:=y) (Digits.zero (xs:=x::xs) (x:=y) (w:=w) zp)
              (Digits.step (x:=x) (Digits.zero za) right)
          simp only [List.length_cons,bits_zero] at e
          convert e using 1
          ring
  | succ d ih =>
    cases ha with
    | step A B =>
      cases hc with
      | step C D =>
        have s := A.small hf
        have t := C.small hf
        simp only [List.length_cons] at s t ⊢
        rw [weave, lo_join s, hi_join s,lo_join t,hi_join t]
        convert Digits.step (ih A C) (Digits.step B D) using 1
        · rfl
        ring

theorem exchange_rep (hf : Fits w b) (ha : Digits w (x::y::xs) d b a u) :
    Digits w (y::x::xs) d b (exchange w xs.length d a) u := by
  induction d generalizing a u with
  | zero => cases ha with | zero za => exact .zero za
  | succ d ih =>
    cases ha with
    | step A B =>
      have s := A.small hf
      simp only [List.length_cons] at s ⊢
      rw [exchange,lo_join s,hi_join s]
      exact weave_rep hf (ih A) B

theorem over_rep {ys : List ℝ} {op : ℕ → ℕ → ℕ}
    (hf : Fits w b) (len : xs.length = ys.length)
    (corr : ∀ {d a u}, Digits w xs d b a u → Digits w ys d b (op d a) u)
    (h : Digits w (x::xs) d b a u) :
    Digits w (x::ys) d b (over w xs.length op d a) u := by
  induction d generalizing a u with
  | zero => cases h with | zero za => exact .zero za
  | succ d ih =>
    cases h with
    | step A B =>
      have s := A.small hf
      simp only [List.length_cons] at s
      rw [over,lo_join s,hi_join s]
      have e := Digits.step (ih A) (corr B)
      rw [←len] at e
      exact e

theorem adjacent_rep (hf : Fits w b) (pre : List ℝ)
    (h : Digits w (pre ++ x::y::xs) d b a u) :
    Digits w (pre ++ y::x::xs) d b (adjacent w xs.length pre.length d a) u := by
  induction pre generalizing d a u with
  | nil => exact exchange_rep hf h
  | cons z pre ih =>
    simp only [List.cons_append, List.length_cons, adjacent]
    have e := over_rep (ys:=pre ++ y::x::xs) hf (by simp) (fun h => ih h) h
    rw [List.length_append,List.length_cons,List.length_cons,Nat.add_comm] at e
    exact e

theorem Digits.resize {w b d : ℕ} {xs : List ℝ} {z : ℕ} {u : ℝ}
    (h : Digits w xs d b z u) (hf : Fits w b) (v : ℕ) :
    Digits v xs d b (Unsigned.resize w v xs.length d z) u := by
  induction xs generalizing z u d with
  | nil => cases h with | nil hz => exact .nil hz
  | cons x xs ih =>
    simp only [List.length_cons,Unsigned.resize]
    induction d generalizing z u with
    | zero => cases h with | zero hz => exact .zero hz
    | succ d hd =>
      cases h with
      | step A B =>
        have e := A.small hf
        simp only [List.length_cons] at e
        rw [resizeHead,lo_join e,hi_join e]
        exact .step (hd A) (ih B)

theorem widen_rep {z : ℤ} (h : Rep w xs d b z u) (hf : Fits w b) (m : ℕ) :
    Rep m xs d b (widen w m b xs.length d z) u :=
  ((lift h).resize hf m).rep

#print axioms adjacent_rep
#print axioms widen_rep
end Unsigned
end D4.Seed
