import CreditThird
import CreditResidual
import CreditPremium

/-! # From fourth-order integer checks to physical pairing
The hypotheses here each refer to the very same six edge rows. The
remainder subtracts the price plus the extra positive contribution.
-/
noncomputable section
namespace D4.Pin.Charge
open D4.Pin.Charge.Quartet D4.Rigidity D4.Six Finset
set_option maxHeartbeats 280000

theorem at_four {A : ℕ → Frac} {s : Points} {F : ℝ}
    (p : -bill (s.list.map slack) (values A s) ≤ amount s.list / 1600)
    (q : F + alpha * bill (s.list.map slack) (fun j => observe s (S4.sym4 (A j))) ≤ fee4) :
    F - D4.Tuple.boundary face s.x s.y s.z s.u s.v s.w ≤ fee4 := by
  unfold values SixPack.list at p
  unfold observe SixPack.list at q
  exact price_to_fee (x:=s.x) (y:=s.y) (z:=s.z) (u:=s.u) (v:=s.v) (w:=s.w)
    (F:=F) (A:=fun j => Frac.atR s.x s.y s.z s.u s.v s.w (S4.sym4 (A j))) p q

theorem fourth_of (R : Frac)
    (hp : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false)
    (ga : ∀ s j, j ∈ range 6 → 0 ≤ values Quartet.edge s j)
    (gr : ∀ {s : Points}, valid s → 0 ≤ observe s R)
    (hm : ∀ {s : Points}, valid s → observe s (Quartet.residual Quartet.edge R) ≤ fee4)
    (ha : ∀ t ∈ cases19, pricedAt t) :
    D4.Tuple.Fourth profile.L profile.T upper face fee4 := by
  have point (s : Points) (v : valid s) :
      Kernel.four profile.L profile.T s.x s.y s.z s.u s.v s.w -
        D4.Tuple.boundary face s.x s.y s.z s.u s.v s.w ≤ fee4 :=
    at_four (s:=s) (A:=Quartet.edge) (F:=Kernel.four profile.L profile.T s.x s.y s.z s.u s.v s.w)
      (charged ga ha v) (residual_ok Quartet.edge R hp hm v (gr v))
  intro x y z u v w h
  have r := point ⟨x,y,z,u,v,w⟩ h
  simp only at r
  exact r

#print axioms fourth_of
end D4.Pin.Charge
