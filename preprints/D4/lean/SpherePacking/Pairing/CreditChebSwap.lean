import CreditChebNatural

namespace D4.Seed.Spectral
open Unsigned
variable {w M b d a c : ℕ} {t x y : Axis} {xs ys : List Axis} {u v : ℝ}

theorem View.weave (hf : Fits w M) (le : b ≤ M)
    (ha : View w M t (y::x.next::xs) d (b/x.rate) a u)
    (hc : View w M t (y::xs) (d+1) b c v) :
    View w M t (y::x::xs) (d+1) b (Unsigned.weave w xs.length d a c) (u+x.val 0*v) := by
  induction d generalizing y b a c u v with
  | zero =>
    cases ha with
    | zero h =>
      cases h with
      | zero za =>
        cases hc with
        | step left right =>
          have h := left.small ((Nat.div_le_self _ _).trans le) hf
          simp only [List.length_cons,bits_zero] at h
          rw [Unsigned.weave,bits_zero,lo_join h,hi_join h]
          cases left with
          | zero zp =>
            have e := View.step (x:=y) (View.zero (x:=y.next) (View.zero (x:=x) zp))
              (View.step (x:=x) (View.zero (x:=x.next) za) right)
            simp only [List.length_cons,bits_zero] at e
            convert e using 1
            ring
  | succ d ih =>
    cases ha with
    | step A B =>
      cases hc with
      | step C D =>
        have s := A.small ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans le)) hf
        have e := C.small ((Nat.div_le_self _ _).trans le) hf
        simp only [List.length_cons] at s e ⊢
        rw [Unsigned.weave, lo_join s, hi_join s,lo_join e,hi_join e]
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm x.rate y.rate,←Nat.div_div_eq_div_mul] at A
        convert View.step (x:=y) (ih ((Nat.div_le_self _ _).trans le) A C)
            (View.step (x:=x) B D) using 1
        · rfl
        ring

theorem View.exchange (hf : Fits w M) (le : b ≤ M)
    (h : View w M t (x::y::xs) d b a u) :
    View w M t (y::x::xs) d b (Unsigned.exchange w xs.length d a) u := by
  induction d generalizing x b a u with
  | zero =>
    cases h with
    | zero h =>
      cases h with
      | zero e =>
        rw [Unsigned.exchange,mul_left_comm]
        exact .zero (.zero e)
  | succ d ih =>
    cases h with
    | step A B =>
      have le' := (Nat.div_le_self b x.rate).trans le
      have s := A.small le' hf
      simp only [List.length_cons] at s ⊢
      rw [Unsigned.exchange,lo_join s,hi_join s]
      exact View.weave hf le (ih le' A) B

theorem View.over {s : Axis} {op : ℕ → ℕ → ℕ}
    (hf : Fits w M) (le : b ≤ M) (len : xs.length = ys.length)
    (base : ∀ z, op 0 z = z)
    (corr : ∀ {d b a u}, b ≤ M → View w M t xs d b a u → View w M s ys d b (op d a) u)
    (h : View w M t (x::xs) d b a u) :
    View w M s (x::ys) d b (Unsigned.over w xs.length op d a) u := by
  induction d generalizing x b a u with
  | zero =>
    cases h with
    | zero h =>
      rw [Unsigned.over]
      have r := corr le h
      rw [base] at r
      exact .zero r
  | succ d ih =>
    cases h with
    | step A B =>
      have le' := (Nat.div_le_self b x.rate).trans le
      have z := A.small le' hf
      simp only [List.length_cons] at z
      rw [Unsigned.over,lo_join z,hi_join z]
      have e := View.step (x:=x) (ih le' A) (corr le B)
      rw [←len] at e
      exact e

lemma adjacent_zero (w n j z : ℕ) : adjacent w n j 0 z = z := by
  cases j <;> rfl

theorem View.adjacent (hf : Fits w M) (pre : List Axis) (le : b ≤ M)
    (h : View w M t (pre ++ x::y::xs) d b a u) :
    View w M t (pre ++ y::x::xs) d b (Unsigned.adjacent w xs.length pre.length d a) u := by
  induction pre generalizing d b a u with
  | nil => exact View.exchange hf le h
  | cons z pre ih =>
    simp only [List.cons_append, List.length_cons, Unsigned.adjacent]
    have e := View.over (ys:=pre ++ y::x::xs) hf le (by simp) (adjacent_zero _ _ _)
      (fun eb h => ih eb h) h
    rw [List.length_append,List.length_cons,List.length_cons,Nat.add_comm] at e
    exact e

lemma View.raiseLast (h : View w M t.next [] d (b/t.rate) a u) :
    View w M t [] (d+1) b a u := by
  cases h with
  | nil hz =>
    apply View.nil
    rw [pow_succ,←Nat.mul_assoc]
    exact (Nat.le_div_iff_mul_le t.pos).mp hz

lemma View.lowerLast (h : View w M t [] (d+1) b a u) :
    View w M t.next [] d (b/t.rate) a u := by
  cases h with
  | nil hz =>
    apply View.nil
    apply (Nat.le_div_iff_mul_le t.pos).mpr
    rw [pow_succ,←Nat.mul_assoc] at hz
    exact hz

lemma join_assoc (k l a b c : ℕ) :
    Unsigned.join k a (Unsigned.join l b c) =
    Unsigned.join (k+l) (Unsigned.join k a b) c := by
  simp only [Unsigned.join_eq,pow_add]
  ring

lemma View.pivot (ha : View w M x.next [t] d (b/x.rate) a u)
    (hc : View w M t [] (d+1) b c v) :
    View w M x [t] (d+1) b (Unsigned.join w c a) (u+x.val 0*v) := by
  induction d generalizing b a u v t with
  | zero =>
    cases ha with
    | zero za =>
      cases hc with
      | nil g =>
        have gg := View.nil (w:=w) (M:=M) (t:=x) (d:=0) (b:=b/t.rate) (a:=c)
          (by rw [pow_zero,Nat.mul_one]; apply (Nat.le_div_iff_mul_le t.pos).mpr; simpa using g)
        have h := View.step (x:=t) (View.zero (x:=t.next) gg) za.raiseLast
        simp only [List.length_nil,bits_zero] at h
        convert h using 1
        change _ = _ + _ * _
        simp only [Axis.next]
        ring
  | succ d ih =>
    cases ha with
    | step hp hq =>
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm x.rate t.rate,←Nat.div_div_eq_div_mul] at hp
      have h := View.step (x:=t) (ih hp hc.lowerLast) hq.raiseLast
      cases hc with
      | nil g =>
        simp only [List.length_nil,zero_add] at h ⊢
        rw [join_assoc,show w + bits w 1 d = bits w 1 (d+1) by
            rw [bits_succ]; simp [bits,slots,Nat.add_comm]]
        convert h using 1
        ring

theorem View.flipLast (hf : Fits w M) (le : b ≤ M)
    (h : View w M t [x] d b a u) :
    View w M x [t] d b (Spectral.flipLast w d a) u := by
  induction d generalizing x b a u with
  | zero =>
    cases h with
    | zero h =>
      cases h with
      | nil hz =>
        rw [Spectral.flipLast]
        simp only [pow_zero,Nat.mul_one] at hz
        convert View.zero (w:=w) (M:=M) (x:=t) (View.nil (t:=x) (d:=0) (a:=a)
          (b:=b) (by simpa using hz)) using 1
        ring
  | succ d ih =>
    cases h with
    | step A B =>
      have le' := (Nat.div_le_self b x.rate).trans le
      have s := A.small le' hf
      simp only [List.length_cons,List.length_nil] at s ⊢
      rw [Spectral.flipLast,lo_join s,hi_join s]
      exact View.pivot (ih le' A) B

lemma deep_zero (w j z : ℕ) : deep w j 0 z = z := by cases j <;> rfl

theorem View.deep (hf : Fits w M) (pre : List Axis) (le : b ≤ M)
    (h : View w M t (pre ++ [x]) d b a u) :
    View w M x (pre ++ [t]) d b (Spectral.deep w pre.length d a) u := by
  induction pre generalizing d b a u with
  | nil => exact View.flipLast hf le h
  | cons z pre ih =>
    simp only [List.cons_append,List.length_cons,Spectral.deep]
    have e := View.over (ys:=pre ++ [t]) hf le (by simp) (deep_zero _ _)
      (fun eb h => ih eb h) h
    rw [List.length_append,List.length_cons,List.length_nil] at e
    exact e

#print axioms View.adjacent
#print axioms View.deep
end D4.Seed.Spectral
