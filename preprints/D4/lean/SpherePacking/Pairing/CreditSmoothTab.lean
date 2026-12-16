import CreditPanelData

/-! The three cyclic centers, the independent edge prices, and the
three ordered crossed terms give the smooth trivariate price. -/
namespace D4.Credit.Triple.Charge
open Tab
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

def Od : Degree := ⟨0,0,0⟩

def join (w : ℕ) :=
  Q.scale 22 (centerTab.cycle w) +
  lineTab.read w Xd Od Od + lineTab.read w Yd Od Od + lineTab.read w Zd Od Od +
  Q.scale 22 (crossTab.xyz w + crossTab.read w Yd Xd Zd + crossTab.read w Zd Xd Yd)

theorem join_test : Q.same 896 (join 896) (smoothTab.xyz 896) = true := by decide +kernel

theorem smooth_valid {f g : D4.Tuple.Face} {l : ℝ → ℝ}
    (H : centerTab.Represents f) (J : crossTab.Represents g)
    (E : lineTab.Represents (fun x _ _ => l x)) :
    smoothTab.Represents (fun x y z =>
      22*(f x y z + f z x y + f y z x) + l x + l y + l z +
      22*(g x y z + g y x z + g z x y)) := by
  refine Tab.proves ?_ join_test
  intro x y z
  have e := ((((H.cycle (w:=896) (x:=x) (y:=y) (z:=z)).scale 22).add
    (E.read Xd Od Od) |>.add (E.read Yd Od Od) |>.add (E.read Zd Od Od)).add
      (((J.xyz.add (J.read Yd Xd Zd)).add (J.read Zd Xd Yd)).scale 22))
  simp only [Nat.cast_ofNat,Degree.value,Xd,Yd,Zd,Od,pow_one,pow_zero,one_mul,mul_one] at e
  exact e

#print axioms smooth_valid
end D4.Credit.Triple.Charge
