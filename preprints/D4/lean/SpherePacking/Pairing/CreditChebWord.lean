import PaymentFastSwap

/-!
A homogeneous word has one implicit final coordinate. Each coordinate
supplies a sequence of real basis values, so a single word may mix powers
and Chebyshev polynomials. Advancing an unprocessed coordinate divides the
coefficient allowance by its scale. This spends the common denominator
only once per degree, even when all six coordinates use different axes.
-/
namespace D4.Seed.Spectral

structure Axis where
  val : ℕ → ℝ
  rate : ℕ
  pos : 0 < rate

def Axis.next (x : Axis) : Axis := ⟨fun i => x.val (i+1), x.rate, x.pos⟩
def Axis.plain (f : ℕ → ℝ) : Axis := ⟨f,1,by decide⟩
noncomputable def ones : Axis := .plain (fun _ => 1)
noncomputable def power (m : ℕ) (hm : 0 < m) (x : ℝ) : Axis :=
  ⟨fun i => ((m:ℝ)*x)^i,2*m,by positivity⟩

inductive Word (w : ℕ) (t : Axis) : List Axis → ℕ → ℕ → ℤ → ℝ → Prop
  | nil {d b : ℕ} {z : ℤ} (hz : z.natAbs*t.rate^d ≤ b) :
      Word w t [] d b z ((z:ℝ)*t.val d)
  | zero {x : Axis} {xs : List Axis} {b : ℕ} {z : ℤ} {u : ℝ}
      (h : Word w t xs 0 b z u) : Word w t (x::xs) 0 b z (x.val 0 * u)
  | step {x : Axis} {xs : List Axis} {d b : ℕ} {p q : ℤ} {u v : ℝ}
      (hp : Word w t (x.next::xs) d (b/x.rate) p u)
      (hq : Word w t xs (d+1) b q v) :
      Word w t (x::xs) (d+1) b (join (bits w (xs.length+1) d) p q) (u+x.val 0*v)

variable {w b c d : ℕ} {t x y : Axis} {xs : List Axis} {z p q : ℤ} {u v : ℝ}

theorem Word.weaken (h : Word w t xs d b z u) (le : b ≤ c) :
    Word w t xs d c z u := by
  induction h generalizing c with
  | nil hz => exact .nil (hz.trans le)
  | zero _ ih => exact .zero (ih le)
  | step _ _ h g => exact .step (h (Nat.div_le_div_right le)) (g le)

private theorem zero_bound {ys : List ℝ} (h : Rep w ys 0 b z u) : z.natAbs ≤ b := by
  cases h with
  | nil h | zero h => exact h

theorem Word.support (h : Word w t xs d b z u) :
    ∃ v, Rep w (List.replicate xs.length 1) d b z v := by
  induction h with
  | @nil d b z hz =>
    have hp : 0 < t.rate^d := pow_pos t.pos _
    have f := Nat.mul_le_mul_left z.natAbs hp
    exact ⟨_, .nil ((Nat.mul_one z.natAbs).symm.le.trans (f.trans hz))⟩
  | zero h ih =>
    obtain ⟨v, hv⟩ := ih
    simp only [List.length_cons, List.replicate_succ]
    exact ⟨_, .zero (zero_bound hv)⟩
  | @step x xs d b p q u v _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨c,hc⟩ := g
    simp only [List.length_cons,List.replicate_succ] at ha ⊢
    have k := Rep.step (ha.weaken (Nat.div_le_self b x.rate)) hc
    rw [List.length_replicate] at k
    exact ⟨_,k⟩

theorem Word.small (h : Word w t xs d b z u) (hw : 0 < w) (fit : Fits w b) :
    2*|z| < (2:ℤ)^(bits w xs.length d) := by
  obtain ⟨_,h⟩ := h.support
  simpa only [List.length_replicate] using h.small hw fit

theorem Word.empty (w : ℕ) (t : Axis) (xs : List Axis) (d b : ℕ) :
    Word w t xs d b 0 0 := by
  induction xs generalizing d b with
  | nil => simpa using (Word.nil (w:=w) (t:=t) (z:=0) (d:=d) (b:=b) (by simp))
  | cons x xs ih =>
    induction d generalizing b x with
    | zero => simpa using (Word.zero (x:=x) (ih 0 b))
    | succ d hd =>
      simpa [join_eq] using (Word.step (x:=x) (hd (x:=x.next) (b:=b/x.rate)) (ih (d+1) b))

theorem Word.add (h : Word w t xs d b p u) (k : Word w t xs d c q v) :
    Word w t xs d (b+c) (p+q) (u+v) := by
  induction h generalizing c q v with
  | nil h =>
    cases k with
    | nil k =>
      rw [←add_mul,←Int.cast_add]
      refine .nil ((Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)).trans ?_)
      rw [Nat.add_mul]
      exact Nat.add_le_add h k
  | zero _ ih =>
    cases k with
    | zero k =>
      rw [←mul_add]
      exact .zero (ih k)
  | @step x xs d b p q u v _ _ hp hq =>
    cases k with
    | step r s =>
      rw [←join_add]
      have le : b/x.rate + c/x.rate ≤ (b+c)/x.rate := by
        apply (Nat.le_div_iff_mul_le x.pos).mpr
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
      convert Word.step (x:=x) ((hp r).weaken le) (hq s) using 1
      ring

theorem Word.scale (h : Word w t xs d b z u) (a : ℤ) :
    Word w t xs d (a.natAbs*b) (a*z) ((a:ℝ)*u) := by
  induction h with
  | nil hz =>
    rw [←mul_assoc,←Int.cast_mul]
    exact .nil (by rw [Int.natAbs_mul,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hz)
  | zero _ ih =>
    rw [mul_left_comm]
    exact .zero ih
  | @step x xs d b p q u v _ _ hp hq =>
    rw [←join_mul]
    have le : a.natAbs*(b/x.rate) ≤ (a.natAbs*b)/x.rate := by
      apply (Nat.le_div_iff_mul_le x.pos).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    convert Word.step (x:=x) (hp.weaken le) hq using 1
    ring

theorem Word.leading (h : Word w t (x.next::xs) d (b/x.rate) p u) :
    Word w t (x::xs) (d+1) b p u := by
  simpa [join_eq] using (Word.step (x:=x) h (Word.empty w t xs (d+1) b))

theorem Word.trailing (x : Axis) (h : Word w t xs (d+1) b q v) :
    Word w t (x::xs) (d+1) b (join (bits w (xs.length+1) d) 0 q) (x.val 0*v) := by
  simpa only [zero_add] using (Word.step (x:=x)
    (Word.empty w t (x.next::xs) d (b/x.rate)) h)

theorem Word.changeHead {a : ℝ} (h : Word w t (x::xs) d b z u)
    (hr : x.rate = y.rate) (hv : ∀ k, y.val k = a*x.val k) :
    Word w t (y::xs) d b z (a*u) := by
  induction d generalizing x y u z b with
  | zero =>
    cases h with
    | zero h =>
      rw [←mul_assoc,←hv]
      exact .zero h
  | succ d ih =>
    cases h with
    | @step _ _ _ _ p q u v A B =>
      have c := ih (y:=y.next) A hr (fun i => hv (i+1))
      rw [hr] at c
      rw [mul_add,←mul_assoc,←hv]
      exact .step c B

theorem Word.start {ys : List ℝ} {m : ℕ} (h : Rep w ys d b z u) (hm : 0 < m) :
    Word w (power m hm 1) (ys.map (power m hm)) d (b*(2*m)^d) z ((m:ℝ)^d*u) := by
  induction h with
  | @nil d b z hz =>
    simpa [power,mul_comm] using
      (Word.nil (t:=power m hm 1) (w:=w) (d:=d) (z:=z) (b:=b*(2*m)^d) (Nat.mul_le_mul_right _ hz))
  | @zero x xs b z hz =>
    have constant (ys : List ℝ) :
        Word w (power m hm 1) (ys.map (power m hm)) 0 b z z := by
      induction ys with
      | nil => simpa [power] using (Word.nil (t:=power m hm 1) (w:=w) (d:=0)
          (b:=b) (z:=z) (by simpa using hz))
      | cons y ys ih => simpa [power] using Word.zero (x:=power m hm y) ih
    simpa using constant (x::xs)
  | @step x xs d b p q a c _ _ hp hq =>
    simp only [List.map_cons,List.length_map] at hp ⊢
    have k := hp.changeHead (y:=(power m hm x).next) (a:=(m:ℝ)*x) rfl
      (fun i => by simp [power, Axis.next,pow_succ',mul_assoc])
    have e : b*(2*m)^(d+1)/(power m hm x).rate = b*(2*m)^d := by
      change b*(2*m)^(d+1)/(2*m) = _
      rw [pow_succ,←mul_assoc,Nat.mul_div_cancel _ (show 0 < 2*m by positivity)]
    rw [←e] at k
    have h := Word.step (x:=power m hm x) k hq
    rw [List.length_map] at h
    convert h using 1
    simp only [power,pow_zero,pow_succ]
    ring

#print axioms Word.start
#print axioms Word.add
#print axioms Word.scale
#print axioms Word.small
end D4.Seed.Spectral
