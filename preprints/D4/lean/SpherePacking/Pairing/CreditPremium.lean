import CreditTables
import CreditQuoteStep
import CreditChebProof
import SpinRect

/-!
The six unsigned multiplier values are combined before changing basis.
On each of the nineteen rectangles a single charge bounds this entire
sum times the product of free shifted slacks. The common denominator
uses the bit shift in the input tables and exactly five factors of 2600.
-/
namespace D4.Pin.Charge.Quartet
open Six Six.Frac Seed.Spectral Finset
set_option maxHeartbeats 700000

def key (i : Band) : Key := ⟨2*(i.low+i.high),i.high-i.low⟩
def axis (i : Band) : Cheb.Axis := ⟨i.low,i.high⟩
def baseScale : ℕ := 24*81*2^202
def priceScale : ℕ := baseScale*2600^5
def panelSum (t : Pattern) (b : ℕ) (z : ℤ) : ℕ :=
  Seed.Spectral.charge 640 14 b 3040000 z (key t.x) (key t.y) (key t.z) (key t.u) (key t.v) (key t.w)

noncomputable section
def offer (r m : ℕ) (A : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range 6, if r ≤ j then (m.choose (j-r)*gap^(j-r))*A j else 0

lemma offer_eq (xs : List ℝ) (m : ℕ) (A : ℕ → ℝ) :
    quote xs m A = weight m xs * offer xs.length m A := by
  rw [quote,offer,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [price,mul_assoc]

def market (s : Points) (t : Pattern) :=
  quote (pick true t.list (s.list.map slack)) ((pick false t.list (s.list.map slack)).length-1)
    (values edge s)

def pricedAt (t : Pattern) :=
  ∀ s : Points, inside t s → rate₄ * market s t ≤ 1/1600

theorem Band.good {i : Band} {x : ℝ} (h : i.Hit x) :
    (key i).good 3040000 x ((axis i).coords 760000 x) := by
  have e : (axis i).inRange 760000 x := by
    simpa [Cheb.Axis.inRange,axis] using h.1
  refine ⟨by cases i <;> decide,?_,abs_le.mpr (Cheb.Axis.range e (by decide))⟩
  exact Cheb.Axis.affine e (by decide)

theorem quoted {t : Pattern} {b : ℕ} {z : ℤ}
    (h : ∀ s : Points, Seed.Rep 640 s.list 14 b z ((priceScale:ℝ) * market s t))
    (hf : Seed.Fits 640 (Seed.Spectral.budget b 14 3040000))
    (pay : panelSum t b z * 1501 * 1600 ≤ 3040000^14 * priceScale * 1000) :
    pricedAt t := by
  intro s hit
  obtain ⟨x,y,v,w,p,q⟩ := hit
  have h₁ := Seed.Spectral.bound (h s) (Band.good x) (Band.good y) (Band.good v)
    (Band.good w) (Band.good p) (Band.good q)
    (by decide) (by decide) hf
  have h₂ : (3040000:ℝ)^14 * (priceScale*market s t) ≤ panelSum t b z := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
    simpa only [Nat.cast_ofNat,panelSum] using h₁
  have h₃ : (panelSum t b z : ℝ) * 1501 * 1600 ≤ (3040000:ℝ)^14 * priceScale * 1000 := by
    exact_mod_cast pay
  unfold rate₄
  have pos : 0 < (priceScale:ℝ) := by exact_mod_cast (show 0 < priceScale by decide)
  apply le_of_mul_le_mul_left _ (show 0 < (3040000:ℝ)^14 * priceScale by positivity)
  linarith only [h₂,h₃]

theorem quoted_ok (ga : ∀ s j, j ∈ range 6 → 0 ≤ values edge s j)
    {t : Pattern} (h : pricedAt t) : quoteOK edge t := by
  intro s v e
  obtain ⟨perm,lo,hi⟩ := split_pool e
  have k := h s e
  unfold market at k
  rw [←pool_eq,←pick_map,←pick_map] at k
  exact priced (fun x hx => ⟨v.left x hx,v.right x hx⟩) rfl perm lo hi (ga s) k

theorem charged (ga : ∀ s j, j ∈ range 6 → 0 ≤ values edge s j)
    (pass : ∀ t ∈ cases19, pricedAt t) {s : Points} (v : valid s) :
    -bill (s.list.map slack) (values edge s) ≤ amount s.list/1600 := by
  obtain ⟨t,h⟩ := represented v
  exact all_ok ga (fun i hi => quoted_ok ga (pass i hi)) t s v h

#print axioms quoted
#print axioms charged
end
end D4.Pin.Charge.Quartet
