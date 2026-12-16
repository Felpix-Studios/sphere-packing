import CornerModel
import WordMixedCost

/-! Three cyclic trials and the symmetrized face give the complete
corner value. Either sum-of-squares form certifies a nonnegative cost
including points on the boundary of the domain. -/
noncomputable section
namespace D4.Formula.Corners
open Credit.Triple Credit.Triple.Tab
set_option maxHeartbeats 1800000

def charge (i k : Bool) : ℕ := 22*(21+i.toNat+i.toNat+k.toNat)

def total (i k : Bool) (a b c f : Tab) (w : ℕ) : Q :=
  a.xyz w + b.read w Zd Xd Yd + c.read w Yd Zd Xd + Q.scale (charge i k) (f.mean w)

def limit : Q := Q.const
  676317382569574979658509256073717195286494280573084469225681143222755648276282713666571
  98008422680344921919515220984009258247672081992916059702962436796291616750316850816378470400

def cost (i k : Bool) (s : Pure.Dyadic) (w : ℕ) :=
  if i = k then Pure.cost s w 3 4 else Mixed.cost s w 3 3 4

def gap (i k : Bool) (a b c f : Tab) (s : Pure.Dyadic) (w : ℕ) : Q :=
  limit - total i k a b c f w - cost i k s w

variable {i k : Bool} {a b c f g : Tab} {w : ℕ} {x y z : ℝ} {s : Pure.Dyadic}

theorem charge_eq (i k : Bool) :
    (charge i k : ℝ) = 22*(21+Bits.flag i+Bits.flag i+Bits.flag k) := by
  cases i <;> cases k <;> norm_num [charge,Bits.flag]

theorem total_valid (ha : a.Represents (bill i i k)) (hb : b.Represents (bill i k i))
    (hc : c.Represents (bill k i i)) (hf : f.Represents (face Data.faceMass)) :
    (total i k a b c f w).Valid w x y z (value x y z i i k) := by
  have h := (((ha.xyz (w:=w) (x:=x) (y:=y) (z:=z)).add (hb.read Zd Xd Yd)).add
    (hc.read Yd Zd Xd)).add (hf.mean.scale (charge i k))
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul,charge_eq] at h
  exact h

theorem limit_valid : limit.Valid w x y z Costs.m4 := by
  have h := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z)
    676317382569574979658509256073717195286494280573084469225681143222755648276282713666571
    (by decide : 0 < 98008422680344921919515220984009258247672081992916059702962436796291616750316850816378470400)
  push_cast at h
  exact h

theorem cost_valid (i k : Bool) (hs : s.Good) (tri : Block.triangle (3/4) (3/4) x y z) :
    ∃ u, (cost i k s w).Valid w x y z u ∧ 0 ≤ u := by
  have h : Block.triangle (((3:ℕ):ℝ)/((4:ℕ):ℝ)) (((3:ℕ):ℝ)/((4:ℕ):ℝ)) x y z := by
    push_cast
    exact tri
  unfold cost
  split
  · exact Pure.cost_valid hs (by decide) h
  · exact Mixed.cost_valid hs (by decide) h

theorem bound (ha : a.Represents (bill i i k)) (hb : b.Represents (bill i k i))
    (hc : c.Represents (bill k i i)) (hf : f.Represents (face Data.faceMass)) (hs : s.Good)
    (eq : Q.same w (gap i k a b c f s w) (g.xyz w) = true)
    (hn : ∀ {x y z : ℝ}, Block.triangle (3/4) (3/4) x y z → 0 ≤ g.val x y z) : Bound i k := by
  intro x y z tri
  obtain ⟨u,hu,hu0⟩ := cost_valid (w:=w) i k hs tri
  have h := ((limit_valid.sub (total_valid ha hb hc hf)).sub hu).unique g.xyz_valid eq
  exact sub_nonneg.mp (hu0.trans (sub_nonneg.mp (h.symm ▸ hn tri)))

#print axioms total_valid
#print axioms limit_valid
#print axioms bound
end D4.Formula.Corners
