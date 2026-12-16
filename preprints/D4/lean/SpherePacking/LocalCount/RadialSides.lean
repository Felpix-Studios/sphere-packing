import RadialBalance
import RadialCharges
import RadialPanel0
import RadialPanel1
import RadialSplitSound
import WordBernBridge

/-! Exact closure on both closed intervals. No assumption about the
angular determinant is used for these two trivariate tables. -/
namespace D4.Radial.Cube
open Credit.Triple
open Six.Box BernBlock

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem bound {x y z t : ℝ} {b q d r : ℕ} {I J : Edge}
    (dg : Diagonal) {side : Bool} {C : List Charge} {a : Table}
    (ok : C.all Charge.ok = true)
    (eq : Q.same 512 (correction side 512 C) (a.read 512) = true)
    (hd : 0 < d) (hb : 62 ≤ b)
    (test : Bridge.verify 768 b q d I J J (moneyTab.read 768 - a.read 768).a
      (moneyTab.read 768 - a.read 768).d r = true)
    (pos : checked b q = true)
    (hx : Hit (I.span d) x t) (hy : Hit (J.span d) y y) (hz : Hit (J.span d) z z)
    (lo : (if side then (1:ℝ)/2 else -1) ≤ x)
    (hi : x ≤ (if side then (3:ℝ)/4 else 1/2)) (sep : 0 ≤ Tilt.gap y z x) :
    offer.line x y z ≤ Costs.m2 := by
  have line := moneyTab.valid (w:=768) (x:=x) (y:=y) (z:=z)
  rw [money_valid dg] at line
  have value := Table.proves (correction_valid (x:=x) (y:=y) (z:=z) side 512 C) eq
  have gap := a.valid (w:=768) (x:=x) (y:=y) (z:=z)
  rw [value] at gap
  have h := Bridge.nonneg (line.sub gap) hd hx hy hz test
    (checked_sound hb pos hx.lower hx.upper hy.lower hy.upper hz.lower hz.upper)
  have g := paid ok hy.lower hy.upper hz.lower hz.upper (locate_range y z side lo hi)
  exact sub_nonneg.mp ((mul_nonneg sep g).trans (sub_nonneg.mp h))

private lemma normalized {d : ℕ} (hd : 0 < d) {y : ℝ} (ly : 0 ≤ y) (hy : y ≤ 1) :
    Hit ((⟨0,d⟩:Edge).span d) y y := by
  refine ⟨?_,ly,hy,?_⟩ <;> simp [Edge.span,Six.Box.blend,hd.ne']

theorem left (dg : Diagonal) {x y z : ℝ}
    (lo : -1 ≤ x) (hi : x ≤ 1/2) (ly : 0 ≤ y) (hy : y ≤ 1)
    (lz : 0 ≤ z) (hz : z ≤ 1) (sep : 0 ≤ Tilt.gap y z x) :
    offer.line x y z ≤ Costs.m2 := by
  have hx : Hit ((⟨-2,1⟩:Edge).span 2) x ((2*x+2)/3) := by
    constructor <;> norm_num [Edge.span,Six.Box.blend] <;> linarith only [lo,hi]
  exact bound (a:=corr0) (side:=false) (I:=⟨-2,1⟩) (J:=⟨0,2⟩) (d:=2) (b:=367)
    dg paid0 corr0_ok (by decide) (by decide) match0 cover0 hx
    (normalized (by decide) ly hy) (normalized (by decide) lz hz) lo hi sep

theorem right (dg : Diagonal) {x y z : ℝ}
    (lo : 1/2 ≤ x) (hi : x ≤ 3/4) (ly : 0 ≤ y) (hy : y ≤ 1)
    (lz : 0 ≤ z) (hz : z ≤ 1) (sep : 0 ≤ Tilt.gap y z x) :
    offer.line x y z ≤ Costs.m2 := by
  have hx : Hit ((⟨2,3⟩:Edge).span 4) x (4*x-2) := by
    constructor <;> norm_num [Edge.span,Six.Box.blend] <;> linarith only [lo,hi]
  exact bound (a:=corr1) (side:=true) (I:=⟨2,3⟩) (J:=⟨0,4⟩) (d:=4) (b:=368)
    dg paid1 corr1_ok (by decide) (by decide) match1 cover1 hx
    (normalized (by decide) ly hy) (normalized (by decide) lz hz) lo hi sep

theorem pair (dg : Diagonal) : offer.Pair := by
  intro x y z lo hi ly hy lz hz sep
  rcases le_total x (1/2) with le | le
  · exact left dg lo le ly hy lz hz sep
  · exact right dg le hi ly hy lz hz sep

#print axioms left
#print axioms right
#print axioms pair
end D4.Radial.Cube
