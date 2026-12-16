import CreditInventory
import CreditAggregate
import CreditSymmetric

/-! # Closed tags and exact endpoint conditions for quartet prices -/
namespace D4.Pin.Charge.Quartet

open Band

instance : Fintype Band where
  elems := {.minus,.loose,.plus}
  complete i := by cases i <;> simp

def Band.low : Band → ℤ
  | minus => -760000
  | loose => -760000
  | plus => 379800

def Band.high : Band → ℤ
  | minus => -759800
  | loose => 380000
  | plus => 380019

abbrev Points := SixPack ℝ

noncomputable section
open D4.Tuple

def Band.Hit (i : Band) (x : ℝ) : Prop :=
  ((i.low:ℝ)/760000 ≤ x ∧ x ≤ (i.high:ℝ)/760000) ∧
    if i = loose then gap ≤ slack x else |slack x| ≤ gap

lemma Band.cover (x : ℝ) (l : -1 ≤ x) (r : x ≤ upper) : ∃ i, Band.Hit i x := by
  rcases le_total gap (slack x) with e|e
  · refine ⟨loose,?_,e⟩
    unfold slack Physical.capSlack gap at e
    have h : x ≤ 1/2 := by
      by_contra! p
      linarith only [e,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+x by linarith only [l])
        (show 1/2-x ≤ 0 by linarith only [p])]
    norm_num [Band.low,Band.high] <;> constructor <;> linarith
  have u : |slack x| ≤ gap := abs_le.mpr ⟨by linarith only [(slack_bounds l r).1,gap_pos],e⟩
  rcases portions l r e with m|p
  · refine ⟨minus,?_,u⟩
    unfold neg width at m
    norm_num [Band.low,Band.high] <;> constructor <;> linarith only [l,(abs_le.mp m).2]
  · refine ⟨plus,?_,u⟩
    unfold pos width at p
    unfold upper at r
    norm_num [Band.low,Band.high] <;> constructor <;> linarith only [r,(abs_le.mp p).1]

lemma Band.minus_hit {x : ℝ} (a : minus.Hit x) : neg x := by
  have g := a.1
  norm_num [Band.low,Band.high] at g
  rw [neg,width,abs_le]
  constructor <;> linarith

lemma Band.plus_hit {x : ℝ} (a : plus.Hit x) : pos x := by
  have g := a.1
  norm_num [Band.low,Band.high] at g
  rw [pos,width,abs_le]
  constructor <;> linarith

lemma Band.no_plus {i : Band} {x : ℝ} (h : i ≠ plus) (a : i.Hit x) : 0 ≤ slack x := by
  have g := a.1
  cases i
  · norm_num [Band.low,Band.high] at g
    exact mul_nonneg (by linarith) (by linarith)
  · simpa [Band.Hit] using gap_pos.le.trans (by simpa using a.2 : gap ≤ slack x)
  · contradiction

def valid (s : Points) : Prop := Shape upper s.x s.y s.z s.u s.v s.w
def inside (t : Pattern) (s : Points) :=
  t.x.Hit s.x ∧ t.y.Hit s.y ∧ t.z.Hit s.z ∧ t.u.Hit s.u ∧ t.v.Hit s.v ∧ t.w.Hit s.w

theorem represented {s : Points} (h : valid s) : ∃ t, inside t s := by
  obtain ⟨a,ha⟩ := Band.cover s.x (h.left _ (by simp)) (h.right _ (by simp))
  obtain ⟨b,hb⟩ := Band.cover s.y (h.left _ (by simp)) (h.right _ (by simp))
  obtain ⟨c,hc⟩ := Band.cover s.z (h.left _ (by simp)) (h.right _ (by simp))
  obtain ⟨d,hd⟩ := Band.cover s.u (h.left _ (by simp)) (h.right _ (by simp))
  obtain ⟨e,he⟩ := Band.cover s.v (h.left _ (by simp)) (h.right _ (by simp))
  obtain ⟨f,hf⟩ := Band.cover s.w (h.left _ (by simp)) (h.right _ (by simp))
  exact ⟨⟨a,b,c,d,e,f⟩,ha,hb,hc,hd,he,hf⟩

#print axioms represented
#print axioms Band.no_plus
end
end D4.Pin.Charge.Quartet
