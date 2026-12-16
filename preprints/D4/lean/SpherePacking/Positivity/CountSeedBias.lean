import PaymentBump

namespace D4.Seed.Unsigned

variable {w b c d : ℕ} {p q z : ℤ} {u v x : ℝ} {xs : List ℝ}

theorem cancel_enc (h : Rep w xs d b z u) :
    dec w b xs.length d (enc w b xs.length d z) = z := by
  obtain ⟨a,ha,rfl⟩ := lift_exists h
  have e : enc w b xs.length d (dec w b xs.length d a) = a := by
    change ((a:ℤ) - _ + _).toNat = a
    rw [sub_add_cancel,Int.toNat_natCast]
  rw [e]

theorem encode_join (hp : Rep w (x::xs) d b p u) (hq : Rep w xs (d+1) b q v) :
    enc w b (xs.length+1) (d+1) (Seed.join (bits w (xs.length+1) d) p q) =
    join (bits w (xs.length+1) d) (enc w b (xs.length+1) d p)
      (enc w b xs.length (d+1) q) := by
  have inject : Function.Injective (dec w b (xs.length+1) (d+1)) := by
    intro a b h
    simp [dec_eq] at h
    exact h
  have h := cancel_enc (hp.step hq)
  have e := cancel_enc hp
  simp only [List.length_cons] at h e
  apply inject
  rw [h,dec_join,e,cancel_enc hq]

theorem timesVar_tight (h : Rep w xs d b z u) (hc : b ≤ c) (hf : Fits w c) (j : ℕ) :
    Rep w xs (d+1) b (timesVar w c xs.length j d z) (var xs j*u) := by
  induction xs generalizing d z u j with
  | nil =>
    have eq := cancel_enc (h.weaken hc)
    cases h with
    | nil t =>
      have e : timesVar w c ([]:List ℝ).length j d z = z := by
        simpa [timesVar,bump,dec_eq,fill] using eq
      rw [e]
      simpa [var] using (Rep.nil (w:=w) (d:=d+1) t)
  | cons x xs ih =>
    cases j with
    | zero =>
      have eq := cancel_enc (h.weaken hc)
      simp only [List.length_cons] at eq ⊢
      rw [timesVar,bump,dec_join,eq]
      simpa [dec_eq,Seed.join_eq,var] using h.leading
    | succ j =>
      simp only [List.length_cons]
      change Rep w _ _ _ _ (var xs j*u)
      induction d generalizing z u with
      | zero =>
        cases h with
        | zero t =>
          have a := (ih (Rep.const w xs t) j).trailing x
          have he : enc w c (xs.length+1) 0 z = enc w c xs.length 0 z := by
            cases xs <;> simp [enc,fill]
          have key : bits w (xs.length+1) 0 = w := by simp [bits,slots]
          have ep (q : ℕ) := dec_join w c xs.length 0 c q
          simp only [key] at ep
          rw [timesVar,bump,bumpTail,he,ep]
          have e : dec w c (xs.length+1) 0 c = 0 := by simp [dec_eq,fill]
          rw [e,Seed.join_eq,zero_add]
          have shift (x : ℤ) : Int.shiftLeft x w = x*2^w := Int.shiftLeft_eq _ _
          simpa only [timesVar,shift,key,zero_add] using a
      | succ d hd =>
        cases h with
        | step A C =>
          have small := (lift (A.weaken hc)).small hf
          simp only [List.length_cons] at small
          rw [timesVar,encode_join (A.weaken hc) (C.weaken hc),bump,bumpTail,
              lo_join small,hi_join small,dec_join]
          have t := Rep.step (hd A) (ih C j)
          simp only [timesVar,bump] at t
          convert t using 1
          ring

#print axioms timesVar_tight
end D4.Seed.Unsigned
