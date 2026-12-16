import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P1
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def step0 : ℤ := quoteEdge% 320 1940759004603794389072690523543353935425258154123965475698125775981040315921024833028096 12 4 0 basket1
theorem step0_ok : MatchPrice.edge 320 1940759004603794389072690523543353935425258154123965475698125775981040315921024833028096 12 4 0 basket1 = step0 := by decide +kernel

def wide : ℤ := widenWord% 320 640 10099709859958146000734281484519613879953043434061116335533046538205333804053013231078211584 14 step0
theorem wide_ok : Unsigned.widen 320 640 10099709859958146000734281484519613879953043434061116335533046538205333804053013231078211584 6 14 step0 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = 2600*((571016656289059234105355109099698926439664816559082194896760411363737600000000:ℝ)) := by
  have h : priceScale = 2600*(571016656289059234105355109099698926439664816559082194896760411363737600000000) := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a x : ℝ) :
    (2600*(k)) * (weight 4 [x] * a) = 2600*(x + (4:ℕ)*gap) * (k * a) := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]
  ac_rfl

theorem scale_value (a x : ℝ) :
    (priceScale:ℝ) * (weight 4 [x] * a) = 2600*(x + (4:ℕ)*gap) * ((571016656289059234105355109099698926439664816559082194896760411363737600000000:ℝ) * a) := by
  rw [scale_cast]
  exact scale_order 571016656289059234105355109099698926439664816559082194896760411363737600000000 a x

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨loose,plus,plus,plus,plus,plus⟩ =
    2600*(slack s.x + (4:ℕ)*gap) * ((571016656289059234105355109099698926439664816559082194896760411363737600000000:ℝ) * offer 1 4 (values edge s)) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [slack s.x] 4 (values edge s))).trans
    (scale_value (offer 1 4 (values edge s)) (slack s.x))

theorem represented (s : Points) : Rep 640 s.list 14 10099709859958146000734281484519613879953043434061116335533046538205333804053013231078211584 wide
    ((priceScale:ℝ) * market s ⟨loose,plus,plus,plus,plus,plus⟩) := by
  have r0 := basket1_rep s
  have r1 := r0.edgeStep (X:=s.x) 4 0 rfl (by decide) step0_ok
  have t := Unsigned.widen_rep r1 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P1
