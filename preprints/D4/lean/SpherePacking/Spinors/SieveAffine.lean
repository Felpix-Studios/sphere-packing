import SieveAffineLine
import CreditChebProof

/-! Restore the original variable order after applying all six affine
changes. The hidden final axis is slack again, so the result is an
ordinary Seed.Rep. -/
namespace D4.Seed
open Spectral
variable {w b c d m a : ℕ} {x y u : ℝ} {l r z : ℤ}
  {x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : ℝ}

theorem Spectral.View.affine_turn {hm : 0 < m} {t i j k s : Axis}
    (eq : (m:ℝ)*x = (l:ℝ)+r*y) (hr : 2*(l.natAbs+r.natAbs) ≤ 3*m)
    (hw : 0 < w) (hf : Fits w (Translate.budget b d m))
    (le : 4*c ≤ Translate.budget b d m)
    (h : View w (Translate.budget b d m) (power m hm x) [ones,i,j,k,s,t] d c a u) :
    View w (Translate.budget b d m) t [ones,monomial y,i,j,k,s] d (4*c)
      (Translate.turn w b d l r m a) u := by
  have lc : c ≤ Translate.budget b d m := by omega
  have g := View.deep (x:=t) hf [ones,i,j,k,s] lc h
  have f := View.front (s:=power m hm x) (xs:=[]) hf lc [ones,i,j,k,s] g
  have e := f.signed.affine_horner eq hr hw (fit_mono hf le)
  exact View.exchange hf le (e.view le)

theorem Spectral.View.affine_end
    (hf : Fits w (Translate.budget b d m)) (le : c ≤ Translate.budget b d m)
    (h : View w (Translate.budget b d m) (monomial y₆)
      [ones,monomial y₁,monomial y₂,monomial y₃,monomial y₄,monomial y₅] d c a u) :
    Rep w [y₁,y₂,y₃,y₄,y₅,y₆] d c (Translate.finish w b d m a) u := by
  let Y := monomial
  have a₁ := View.exchange hf le h
  have a₂ := View.adjacent (x:=ones) (y:=Y y₂) (xs:=[Y y₃,Y y₄,Y y₅]) hf [Y y₁] le a₁
  have a₃ := View.adjacent (x:=ones) (y:=Y y₃) (xs:=[Y y₄,Y y₅]) hf [Y y₁,Y y₂] le a₂
  have a₄ := View.adjacent (x:=ones) (y:=Y y₄) (xs:=[Y y₅]) hf [Y y₁,Y y₂,Y y₃] le a₃
  have a₅ := View.adjacent (x:=ones) (y:=Y y₅) (xs:=[]) hf [Y y₁,Y y₂,Y y₃,Y y₄] le a₄
  have a₆ := View.deep (x:=ones) hf [Y y₁,Y y₂,Y y₃,Y y₄,Y y₅] le a₅
  exact Word.finish (ys:=[y₁,y₂,y₃,y₄,y₅,y₆]) a₆.signed

theorem Rep.affine (h : Rep w [x₁,x₂,x₃,x₄,x₅,x₆] d b z u)
    (hm : 0 < m) (hr : 2*(l.natAbs+r.natAbs) ≤ 3*m)
    (h₁ : (m:ℝ)*x₁ = (l:ℝ)+r*y₁) (h₂ : (m:ℝ)*x₂ = (l:ℝ)+r*y₂)
    (h₃ : (m:ℝ)*x₃ = (l:ℝ)+r*y₃) (h₄ : (m:ℝ)*x₄ = (l:ℝ)+r*y₄)
    (h₅ : (m:ℝ)*x₅ = (l:ℝ)+r*y₅) (h₆ : (m:ℝ)*x₆ = (l:ℝ)+r*y₆)
    (hw : 0 < w) (hf : Fits w (b*(2*m)^d*4^6)) :
    Rep w [y₁,y₂,y₃,y₄,y₅,y₆] d (b*(2*m)^d*4^6) (Seed.affine w b d l r m z)
      ((m:ℝ)^d*u) := by
  change Fits w (Translate.budget b d m) at hf
  have a₀ := View.unpin hm hw hf (by unfold Translate.budget; omega) h
  have a₁ := View.affine_turn h₆ hr hw hf (by unfold Translate.budget; omega) a₀
  have a₂ := View.affine_turn h₅ hr hw hf (by unfold Translate.budget; omega) a₁
  have a₃ := View.affine_turn h₄ hr hw hf (by unfold Translate.budget; omega) a₂
  have a₄ := View.affine_turn h₃ hr hw hf (by unfold Translate.budget; omega) a₃
  have a₅ := View.affine_turn h₂ hr hw hf (by unfold Translate.budget; omega) a₄
  have a₆ := View.affine_turn h₁ hr hw hf (by unfold Translate.budget; omega) a₅
  exact (View.affine_end hf (by unfold Translate.budget; omega) a₆).weaken (by omega)

#print axioms Spectral.View.affine_turn
#print axioms Spectral.View.affine_end
#print axioms Rep.affine
end D4.Seed
