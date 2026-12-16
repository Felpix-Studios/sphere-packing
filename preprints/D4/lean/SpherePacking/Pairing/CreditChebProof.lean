import CreditChebSwap
import CreditChebLine

namespace D4.Seed.Spectral
open D4.Six D4.Short
variable {w M b d m a : ℕ} {t s : Axis} {xs : List Axis} {u : ℝ}
  {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} {z : ℤ}

theorem View.front (hf : Fits w M) (le : b ≤ M) (pre : List Axis)
    (h : View w M t (pre ++ s::xs) d b a u) :
    View w M t (s::(pre ++ xs)) d b (Spectral.front w pre.length xs.length d a) u := by
  induction pre using List.reverseRecOn generalizing a xs with
  | nil => exact h
  | append_singleton pre x ih =>
    rw [List.append_assoc,List.singleton_append] at h
    have g := View.adjacent (x:=x) (y:=s) (xs:=xs) hf pre le h
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
        Spectral.front]
    exact ih g

theorem View.unpin (hm : 0 < m) (hw : 0 < w) (hf : Fits w M) (le : b*(2*m)^d ≤ M)
    (h : Rep w [x₁,x₂,x₃,x₄,x₅,x₆] d b z u) :
    View w M (power m hm x₆) [ones,power m hm x₁,power m hm x₂,power m hm x₃,
      power m hm x₄,power m hm x₅] d (b*(2*m)^d) (Spectral.unpin w M d m z) ((m:ℝ)^d*u) := by
  let pre := [power m hm x₁,power m hm x₂,power m hm x₃,power m hm x₄,power m hm x₅]
  have k := View.deep (x:=power m hm x₆) hf pre le ((Word.start h hm).view le)
  have p := View.front (s:=power m hm 1) (xs:=[]) hf le pre k
  exact (p.signed.raiseSlack hw (fit_mono hf le)).view le

def Key.good (k : Key) (m : ℕ) (x y : ℝ) : Prop :=
  k.fits m ∧ (k.l:ℝ)+k.r*(2*y) = (m:ℝ)*x ∧ |y| ≤ 1

lemma Key.good.unit {k : Key} {x y : ℝ} (h : k.good m x y) : unitAxis (wave y) :=
  fun i => Cheb.cheb_bound (abs_le.mp h.2.2) i

theorem View.pass {hm : 0 < m} {x y : ℝ} {k : Key} (ha : k.good m x y)
    (hw : 0 < w) (hf : Fits w M) (le : 4*b ≤ M)
    (pre post : List Axis) (len : pre.length + post.length = 4)
    (h : View w M t ((ones::pre) ++ power m hm x::post) d b a u) :
    View w M t (ones::wave y::(pre ++ post)) d (4*b) (Spectral.pass w M d pre.length k a) u := by
  have l : b ≤ M := by omega
  have f := View.front (xs:=post) (s:=power m hm x) hf l (ones::pre) h
  have e := f.signed.horner ha.2.1 ha.1 hw (fit_mono hf le)
  have p := View.exchange hf le (e.view le)
  have eq : 4 - pre.length = post.length := by omega
  have app : pre.append post = pre ++ post := rfl
  simpa only [Spectral.pass,List.cons_append,app,List.length_cons,List.length_append,len,eq] using p

theorem bound {k₁ k₂ k₃ k₄ k₅ k₆ : Key} {y₁ y₂ y₃ y₄ y₅ y₆ : ℝ}
    (h : Rep w [x₁,x₂,x₃,x₄,x₅,x₆] d b z u)
    (h₁ : k₁.good m x₁ y₁) (h₂ : k₂.good m x₂ y₂) (h₃ : k₃.good m x₃ y₃)
    (h₄ : k₄.good m x₄ y₄) (h₅ : k₅.good m x₅ y₅) (h₆ : k₆.good m x₆ y₆)
    (hm : 0 < m) (hw : 0 < w) (hf : Fits w (budget b d m)) :
    (m:ℝ)^d * |u| ≤ charge w d b m z k₁ k₂ k₃ k₄ k₅ k₆ := by
  let X := power m hm
  let C := wave
  have a₀ := View.unpin hm hw hf (by unfold budget; omega) h
  have a₁ := View.pass h₁ hw hf (by unfold budget; omega) [] [X x₂,X x₃,X x₄,X x₅]
    rfl (hm:=hm) a₀
  have a₂ := View.pass h₂ hw hf (by unfold budget; omega) [C y₁] [X x₃,X x₄,X x₅]
    rfl (hm:=hm) a₁
  have a₃ := View.pass h₃ hw hf (by unfold budget; omega) [C y₂,C y₁] [X x₄,X x₅]
    rfl (hm:=hm) a₂
  have a₄ := View.pass h₄ hw hf (by unfold budget; omega) [C y₃,C y₂,C y₁] [X x₅]
    rfl (hm:=hm) a₃
  have a₅ := View.pass h₅ hw hf (by unfold budget; omega) [C y₄,C y₃,C y₂,C y₁] []
    rfl (hm:=hm) a₄
  have g := View.deep (x:=C y₁) hf [ones,C y₅,C y₄,C y₃,C y₂] (by unfold budget; omega) a₅
  have a₆ := View.pass h₆ hw hf (by unfold budget; omega) [C y₅,C y₄,C y₃,C y₂] []
    rfl (hm:=hm) g
  have e := a₆.charge (by unfold budget; omega) hf h₁.unit (by
    simp only [List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨fun i => by simp [ones,Axis.plain],h₆.unit,h₅.unit,h₄.unit,h₃.unit,h₂.unit,
      by simp⟩)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (m:ℝ)^d by positivity)] at e
  exact e

lemma cube_good {x : ℝ} (h : |x| ≤ 1) : cube.good 2 x x :=
  ⟨by decide,by norm_num [cube],h⟩

theorem uniform (h : Rep w [x₁,x₂,x₃,x₄,x₅,x₆] d b z u)
    (h₁ : |x₁| ≤ 1) (h₂ : |x₂| ≤ 1) (h₃ : |x₃| ≤ 1)
    (h₄ : |x₄| ≤ 1) (h₅ : |x₅| ≤ 1) (h₆ : |x₆| ≤ 1)
    (hw : 0 < w) (hf : Fits w (b*4^d*4^6)) :
    (2:ℝ)^d * |u| ≤ uniformCharge w d b z := by
  simpa only [uniformCharge,Nat.cast_ofNat] using bound h (cube_good h₁) (cube_good h₂) (cube_good h₃)
    (cube_good h₄) (cube_good h₅) (cube_good h₆) (by decide) hw hf

#print axioms bound
#print axioms uniform
end D4.Seed.Spectral
