import CreditChebOps
import CreditChebWord
import SpinChebRows

namespace D4.Seed.Spectral
open D4.Six D4.Short

noncomputable def wave (y : ℝ) : Axis := .plain (fun i => T i y)
noncomputable def prev (y : ℝ) : Axis := .plain (fun i => T (if i=0 then 1 else i-1) y)

variable {w b d m : ℕ} {t x y : Axis} {xs : List Axis} {z : ℤ} {u v : ℝ}

lemma Word.factor {a : ℝ} (h : Word w t (x::xs) d b z u) (hr : x.rate = y.rate)
    (hv : ∀ k, x.val k = a*y.val k) :
    ∃ v, Word w t (y::xs) d b z v ∧ u = a*v := by
  induction d generalizing x y u z b with
  | zero =>
    cases h with
    | zero h => exact ⟨_,.zero h,by rw [hv,mul_assoc]⟩
  | succ d ih =>
    cases h with
    | step A B =>
      obtain ⟨v,k,e⟩ := ih (y:=y.next) A hr (fun i => hv (i+1))
      rw [hr] at k
      exact ⟨_,.step k B,by rw [e,hv,mul_add,mul_assoc]⟩

lemma Word.decompose {f g : Axis} {a : ℝ} (h : Word w t (x::xs) d b z u)
    (hf : x.rate = f.rate) (hg : x.rate = g.rate)
    (hv : ∀ k, f.val k + g.val k = a*x.val k) :
    ∃ r s, Word w t (f::xs) d b z r ∧ Word w t (g::xs) d b z s ∧ r+s = a*u := by
  induction d generalizing x f g u z b with
  | zero =>
    cases h with
    | zero h => exact ⟨_,_,.zero h,.zero h,by rw [←add_mul,hv,mul_assoc]⟩
  | succ d ih =>
    cases h with
    | step A B =>
      obtain ⟨r,s,P,Q,e⟩ := ih (f:=f.next) (g:=g.next) A hf hg (fun i => hv (i+1))
      rw [hf] at P
      rw [hg] at Q
      refine ⟨_,_,.step P B,.step Q B,?_⟩
      rw [add_add_add_comm,e,←add_mul,hv,mul_assoc,mul_add]

lemma Word.lag (h : Word w t (x::ones::xs) d b z u) (hr : x.rate = 1)
    (hw : 0 < w) (hf : Fits w b) :
    Word w t (x::ones::xs) (d+1) b (Spectral.lag w (xs.length+2) d z) u := by
  induction d generalizing x z u with
  | zero =>
    cases h with
    | @zero _ _ _ z u h =>
      have a := Word.trailing x (Word.leading (x:=ones) (b:=b) (u:=u) (p:=z) (xs:=xs) (t:=t) (w:=w) (d:=0) (by simpa [ones,Axis.plain,Axis.next] using h))
      simpa [Spectral.lag,join_eq,show Int.shiftLeft z w = z*2^w from Int.shiftLeft_eq _ _,bits,slots] using a
  | succ d ih =>
    cases h with
    | step A B =>
      rw [hr,Nat.div_one] at A
      have s := A.small hw hf
      simp only [List.length_cons] at s ⊢
      rw [Spectral.lag,low_join s,high_join s]
      refine .step ?_ ?_
      · rw [hr,Nat.div_one]
        exact ih A hr
      · exact Word.leading (x:=ones) (b:=b) (by simpa [ones,Axis.plain,Axis.next] using B)

lemma Word.back {r : ℝ} (h : Word w t (prev r::ones::xs) d b z u)
    (hw : 0 < w) (hf : Fits w b) :
    Word w t (wave r::ones::xs) (d+1) (b+b) (Spectral.back w (xs.length+2) d z) u := by
  cases d with
  | zero =>
    cases h with
    | zero h =>
      rw [Spectral.back]
      refine (Word.leading (x:=wave r) (b:=b) ?_).weaken (Nat.le_add_right _ _)
      simpa [prev,wave,Axis.next,Axis.plain] using Word.zero (x:=(wave r).next) h
  | succ d =>
    cases h with
    | @step _ _ _ _ p q u v A B =>
      have a : Word w t (wave r::ones::xs) d b p u := by
        simpa [prev,wave,Axis.next,Axis.plain] using A
      have s := a.small hw hf
      simp only [List.length_cons] at s ⊢
      rw [Spectral.back,low_join s,high_join s]
      have e := (a.lag rfl hw hf).lag rfl hw hf
      have g := Word.trailing (wave r).next B
      have f := Word.leading (x:=wave r) (b:=b) (w:=w) (t:=t) (d:=d+1) (xs:=ones::xs)
        (p:=join (bits w (xs.length+2) d) 0 q) (u:=(wave r).next.val 0*v)
        (by simpa [wave,Axis.plain] using g)
      have j := e.add f
      simpa [prev,wave,Axis.next,Axis.plain] using j


lemma Word.line {a : ℝ} (l r : ℤ) (h : Word w t (wave a::ones::xs) d b z u)
    (hw : 0 < w) (hf : Fits w b) :
    Word w t (wave a::ones::xs) (d+1) ((l.natAbs+3*r.natAbs)*b)
      (Spectral.line w (xs.length+2) d l r z) (((l:ℝ)+r*(2*a))*u) := by
  obtain ⟨v,s,hv,hs,e⟩ := h.decompose (f:=(wave a).next) (g:=prev a)
    (a:=2*a) rfl rfl (Cheb.update a)
  have plus := Word.leading (x:=wave a) (b:=b) (p:=z) (u:=v) (w:=w) (t:=t) (xs:=ones::xs) (d:=d)
    (by simpa [wave,Axis.plain] using hv)
  have minus := hs.back hw hf
  have total := ((h.lag rfl hw hf).scale l).add ((plus.add minus).scale r)
  have eq : Spectral.line w (xs.length+2) d l r z =
      l*Spectral.lag w (xs.length+2) d z + r*(z+Spectral.back w (xs.length+2) d z) := by
    change (if l == 0 then _ else _) = _
    split
    · rename_i h
      rw [beq_iff_eq.mp h,zero_mul,zero_add]
      rfl
    · rfl
  rw [eq]
  convert total using 1
  · ring
  · rw [e]; ring

lemma fit_mono {c : ℕ} (hf : Fits w b) (le : c ≤ b) : Fits w c :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2 le) hf

lemma Word.horner {x y : ℝ} {hm : 0 < m} {l r : ℤ}
    (h : Word w t (power m hm x::ones::xs) d b z u)
    (ha : (l:ℝ)+r*(2*y) = (m:ℝ)*x)
    (hr : 2*(l.natAbs+3*r.natAbs) ≤ 3*m)
    (hw : 0 < w) (hf : Fits w (4*b)) :
    Word w t (wave y::ones::xs) d (4*b) (Spectral.horner w (xs.length+2) l r d z) u := by
  induction d generalizing b z u with
  | zero =>
    cases h with
    | zero h =>
      rw [Spectral.horner]
      simpa [power,wave,Axis.plain,T_zero] using
        (Word.zero (x:=wave y) (h.weaken (show b ≤ 4*b by omega)))
  | succ d ih =>
    cases h with
    | @step _ _ _ _ p q v c A B =>
      obtain ⟨v',A',e⟩ := A.factor (y:=power m hm x) (a:=(m:ℝ)*x) rfl
        (fun i => by simp [Axis.next,power,pow_succ'])
      change Word w t _ d (b/(2*m)) p v' at A'
      have hf' := fit_mono hf (Nat.mul_le_mul_left 4 (Nat.div_le_self b (2*m)))
      have s := A'.small hw (fit_mono hf' (show b/(2*m) ≤ 4*(b/(2*m)) by omega))
      simp only [List.length_cons] at s ⊢
      rw [Spectral.horner,low_join s,high_join s]
      have hp := (ih A' hf').line l r hw hf'
      have hq := Word.trailing (wave y) B
      have le : (l.natAbs+3*r.natAbs)*(4*(b/(2*m))) + b ≤ 4*b := by
        have h1 := Nat.mul_le_mul_right (2*(b/(2*m))) hr
        have h2 := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self b (2*m))
        nlinarith only [h1,h2]
      have H := (hp.add hq).weaken le
      rw [ha,←e] at H
      simpa [power,wave,Axis.plain,T_zero] using H

lemma Word.raiseSlack {hm : 0 < m} (h : Word w t (power m hm 1::xs) d b z u)
    (hw : 0 < w) (hf : Fits w b) :
    Word w t (ones::xs) d b (Spectral.raiseSlack w (xs.length+1) m d z) u := by
  induction d generalizing b z u with
  | zero =>
    cases h with
    | zero h =>
      rw [Spectral.raiseSlack]
      simpa [power,ones,Axis.plain] using (Word.zero (x:=ones) h)
  | succ d ih =>
    cases h with
    | @step _ _ _ _ p q v c A B =>
      obtain ⟨v',A',e⟩ := A.factor (y:=power m hm 1) (a:=(m:ℝ)) rfl
        (fun i => by simp [Axis.next,power,pow_succ'])
      change Word w t _ d (b/(2*m)) p v' at A'
      have hf' := fit_mono hf (Nat.div_le_self b (2*m))
      have s := A'.small hw hf'
      simp only [List.length_cons] at s ⊢
      rw [Spectral.raiseSlack,low_join s,high_join s]
      have le : (m:ℤ).natAbs*(b/(2*m)) ≤ b := by
        rw [Int.natAbs_natCast,Nat.mul_comm]
        exact (Nat.mul_le_mul_left _ (by omega : m ≤ 2*m)).trans (Nat.div_mul_le_self _ _)
      have k := ((ih A' hf').scale (m:ℤ)).weaken le
      rw [Int.cast_natCast,←e] at k
      change Word w t (ones::xs) d b (Int.ofNat m * _) v at k
      have f := Word.step (x:=ones) (b:=b) (p:=(m:ℤ)*Spectral.raiseSlack w (xs.length+1) m d p)
        (u:=v) (by simpa [ones,Axis.plain,Axis.next] using k) B
      simpa [ones,power,Axis.plain] using f

#print axioms Word.horner
#print axioms Word.raiseSlack
end D4.Seed.Spectral
