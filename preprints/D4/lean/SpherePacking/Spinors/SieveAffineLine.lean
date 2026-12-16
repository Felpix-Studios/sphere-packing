import SieveAffineOps
import CreditChebLine

/-! Unprocessed powers carry rate 2m. Each affine Horner multiplication
costs at most 3m/2, so a factor four in the allowance handles all depths
of a single axis. No restriction on the evaluation point is needed. -/
namespace D4.Seed.Spectral

noncomputable def monomial (x : ℝ) : Axis := .plain (fun i => x^i)

variable {w b d m : ℕ} {t : Axis} {xs : List Axis} {z : ℤ}
  {u x y : ℝ} {l r : ℤ}

lemma Word.affine_line (l r : ℤ)
    (h : Word w t (monomial y::ones::xs) d b z u) (hw : 0 < w) (hf : Fits w b) :
    Word w t (monomial y::ones::xs) (d+1) ((l.natAbs+r.natAbs)*b)
      (Translate.line w (xs.length+2) d l r z) (((l:ℝ)+r*y)*u) := by
  have hx := h.changeHead (y:=(monomial y).next) (a:=y) rfl
    (fun i => by simp [Axis.next,monomial,Axis.plain,pow_succ'])
  have lead := Word.leading (x:=monomial y) (b:=b) (p:=z) (u:=y*u)
    (by simpa [monomial,Axis.plain] using hx)
  have total := ((h.lag rfl hw hf).scale l).add (lead.scale r)
  rw [Nat.add_mul,add_mul,mul_assoc]
  exact total

lemma Word.affine_horner {hm : 0 < m}
    (h : Word w t (power m hm x::ones::xs) d b z u)
    (eq : (m:ℝ)*x = (l:ℝ)+r*y) (hr : 2*(l.natAbs+r.natAbs) ≤ 3*m)
    (hw : 0 < w) (hf : Fits w (4*b)) :
    Word w t (monomial y::ones::xs) d (4*b)
      (Translate.horner w (xs.length+2) l r d z) u := by
  induction d generalizing b z u with
  | zero =>
    cases h with
    | zero h =>
      rw [Translate.horner]
      simpa [power,monomial,Axis.plain] using
        (Word.zero (x:=monomial y) (h.weaken (show b ≤ 4*b by omega)))
  | succ d ih =>
    cases h with
    | @step _ _ _ _ p q v c A B =>
      obtain ⟨v',A',e⟩ := A.factor (y:=power m hm x) (a:=(m:ℝ)*x) rfl
        (fun i => by simp [Axis.next,power,pow_succ'])
      change Word w t _ d (b/(2*m)) p v' at A'
      have hf' := fit_mono hf (Nat.mul_le_mul_left 4 (Nat.div_le_self b (2*m)))
      have s := A'.small hw (fit_mono hf' (show b/(2*m) ≤ 4*(b/(2*m)) by omega))
      simp only [List.length_cons] at s ⊢
      rw [Translate.horner,low_join s,high_join s]
      have hp := (ih A' hf').affine_line l r hw hf'
      have hq := Word.trailing (monomial y) B
      have le : (l.natAbs+r.natAbs)*(4*(b/(2*m))) + b ≤ 4*b := by
        have h1 := Nat.mul_le_mul_right (2*(b/(2*m))) hr
        have h2 := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self b (2*m))
        nlinarith only [h1,h2]
      have H := (hp.add hq).weaken le
      rw [←eq,←e] at H
      simpa [power,monomial,Axis.plain] using H

private lemma constant {ys : List ℝ} (h : Word w ones (ys.map monomial) 0 b z u) :
    z.natAbs ≤ b ∧ u = z := by
  induction ys generalizing u with
  | nil =>
    cases h with
    | nil hz => simp [ones,Axis.plain] at hz ⊢; exact hz
  | cons y ys ih =>
    cases h with
    | zero e => simpa [monomial,Axis.plain] using ih e

theorem Word.finish {ys : List ℝ} (h : Word w ones (ys.map monomial) d b z u) :
    Rep w ys d b z u := by
  induction ys generalizing d z u with
  | nil =>
    cases h with
    | nil hz =>
      simp [ones,Axis.plain] at hz ⊢
      exact .nil hz
  | cons x ys ih =>
    induction d generalizing z u with
    | zero =>
      obtain ⟨le,rfl⟩ := constant h
      exact .zero le
    | succ d hd =>
      cases h with
      | step A B =>
        obtain ⟨u,A',e⟩ := A.factor (y:=monomial x) (a:=x) rfl
          (fun i => by simp [Axis.next,monomial,Axis.plain,pow_succ'])
        rw [show (monomial x).rate = 1 by rfl,Nat.div_one] at A'
        rw [List.length_map,e,show (monomial x).val 0 = 1 by simp [monomial,Axis.plain],one_mul]
        exact .step (hd A') (ih B)

#print axioms Word.affine_horner
#print axioms Word.finish
end D4.Seed.Spectral
