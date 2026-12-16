import CreditData
import CreditWindow
import CountQBasisSound
import CountQTab
import WordBernBridge
import BernCheckProof

/-! Exact real interpretation of the matching price, harmonic sum and
leg contraction. The panel lemma only needs a checked representation
of the smooth part. The penalty remains affine on each closed part. -/
noncomputable section
namespace D4.Credit.Triple.Charge
open D4.Pin.Charge D4.Pin.Charge.Panel

def price : Q := (Q.const 19737220982466 1000000000000000)^2
def harmonics (p : Q) : Q :=
  Q.sum (fun k => (Q.const (harmonicRoot k) 1000000000000000)^2 * Q.zonal p (k+1)) 16
def pivot (p q r : Q) :=
  Q.transverse Block.single pivotBank 20001 40000 20001 40000 false false p q r
def cost (i : Part) (p : Q) :=
  if i = 0 then price * (1-Q.scale 100 (1+p)) else if i = 1 then 0 else p-Q.const 1 2
def gap (w : ℕ) (i j k : Part) (r : Tab) :=
  Q.const 1 800000 - (r.xyz w - cost i (Q.X w) - cost j (Q.Y w) - cost k (Q.Z w))
def edge (i : Part) : BernBlock.Edge := ⟨lo i, hi i⟩
def compare (w a u d : ℕ) (i j k : Part) (r : Tab) :=
  let p := gap w i j k r
  Bridge.verify w a u 40000 (edge i) (edge j) (edge k) p.a p.d d

variable {w : ℕ} {x y z t u v : ℝ} {p r s : Q}

theorem price_valid : price.Valid w x y z q := by
  have b := (Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z)
    19737220982466 (by decide : 0 < 1000000000000000)).pow 2
  rw [Int.cast_ofNat,Nat.cast_ofNat] at b
  exact b

theorem harmonics_valid (h : p.Valid w x y z t) :
    (harmonics p).Valid w x y z (harmonic t) := by
  unfold harmonics harmonic
  apply Q.sum_valid
  intro k
  have a := ((Q.const_valid (harmonicRoot k : ℤ)
    (by decide : 0 < 1000000000000000)).pow 2).mul (h.zonal (k+1))
  rw [Int.cast_natCast,Nat.cast_ofNat] at a
  exact a

theorem pivot_valid (h : p.Valid w x y z t) (j : r.Valid w x y z u) (k : s.Valid w x y z v) :
    (pivot p r s).Valid w x y z
      (Block.transverse Block.single pivotBank upper upper false false t u v) := by
  have b := Q.transverse_valid Block.single pivotBank (cx:=20001) (cy:=20001)
    (by decide : 0 < 40000) (by decide : 0 < 40000) false false h j k
  rw [show ((20001:ℕ):ℝ)/((40000:ℕ):ℝ) = upper by norm_num [upper]] at b
  exact b

theorem cost_valid (i : Part) (h : p.Valid w x y z t) :
    (cost i p).Valid w x y z (linear i t) := by
  unfold cost linear
  split
  · have e := price_valid.mul (Q.one_valid.sub ((Q.one_valid.add h).scale 100))
    rw [Nat.cast_ofNat] at e
    exact e
  · split
    · exact Q.zero_valid
    · have e := h.sub (Q.const_valid 1 (by decide : 0 < 2))
      rw [Int.cast_one,Nat.cast_ofNat] at e
      exact e

theorem gap_valid {r : Tab} {F : D4.Tuple.Face} (h : r.Represents F) (i j k : Part) :
    (gap w i j k r).Valid w x y z
      (fee3 - (F x y z - linear i x - linear j y - linear k z)) := by
  have g := (Q.const_valid 1 (by decide : 0 < 800000)).sub
    (((h.xyz (w:=w) (x:=x) (y:=y) (z:=z)).sub (cost_valid i Q.x_valid)).sub
      (cost_valid j Q.y_valid) |>.sub (cost_valid k Q.z_valid))
  rw [Int.cast_one,Nat.cast_ofNat] at g
  exact g

theorem edge_hit {i : Part} (h : Inside i x) :
    ∃ a, Six.Box.Hit ((edge i).span 40000) x a := by
  obtain ⟨a,g⟩ := hit h
  have e : (edge i).span 40000 = span i := by simp [BernBlock.Edge.span,edge,span]
  exact ⟨a,e.symm ▸ g⟩

theorem bound {r : Tab} {F : D4.Tuple.Face} {i j k : Part} {a u d : ℕ}
    (h : r.Represents F) (ok : compare w a u d i j k r = true)
    (test : BernBlock.Valid a .x 40000 (edge i) (edge j) (edge k) u) :
    Bound F i j k := by
  intro x y z b c e m
  obtain ⟨t,hx⟩ := edge_hit b
  obtain ⟨v,hy⟩ := edge_hit c
  obtain ⟨s,hz⟩ := edge_hit e
  have legal : Six.Box.Legal x y z :=
    ⟨(valid b).1,(valid b).2,(valid c).1,(valid c).2,(valid e).1,(valid e).2,m⟩
  apply sub_nonneg.mp
  exact Bridge.nonneg (w:=w) (a:=a) (q:=u) (r:=d)
    (gap_valid h i j k) (by decide : 0 < 40000) hx hy hz ok (test legal hx hy hz)

#print axioms pivot_valid
#print axioms harmonics_valid
#print axioms bound
end D4.Credit.Triple.Charge
