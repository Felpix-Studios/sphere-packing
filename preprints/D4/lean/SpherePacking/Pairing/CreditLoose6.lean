import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P6
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def step0 : ℤ := quoteEdge% 320 746158786979833971395311061146231152466102460702372341865913742768706265591312285696 10 3 5 basket2
theorem step0_ok : MatchPrice.edge 320 746158786979833971395311061146231152466102460702372341865913742768706265591312285696 10 3 5 basket2 = step0 := by decide +kernel

def step1 : ℤ := quoteEdge% 320 3882264168656076153169803451143840686281131103034443294728349203625578699871597822476288 12 3 0 step0
theorem step1_ok : MatchPrice.edge 320 3882264168656076153169803451143840686281131103034443294728349203625578699871597822476288 12 3 0 step0 = step1 := by decide +kernel

def wide : ℤ := widenWord% 320 640 20199420469517564224942487356301403090720725129088208462471600906463885975431923470344126464 14 step1
theorem wide_ok : Unsigned.widen 320 640 20199420469517564224942487356301403090720725129088208462471600906463885975431923470344126464 6 14 step1 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = 2600*(2600*((219621790880407397732828888115268817861409544830416228806446312062976000000:ℝ))) := by
  have h : priceScale = 2600*(2600*(219621790880407397732828888115268817861409544830416228806446312062976000000)) := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a x w : ℝ) :
    (2600*(2600*(k))) * (weight 3 [x,w] * a) = 2600*(x + (3:ℕ)*gap) * (2600*(w + (3:ℕ)*gap) * (k * a)) := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]
  ac_rfl

theorem scale_value (a x w : ℝ) :
    (priceScale:ℝ) * (weight 3 [x,w] * a) = 2600*(x + (3:ℕ)*gap) * (2600*(w + (3:ℕ)*gap) * ((219621790880407397732828888115268817861409544830416228806446312062976000000:ℝ) * a)) := by
  rw [scale_cast]
  exact scale_order 219621790880407397732828888115268817861409544830416228806446312062976000000 a x w

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨loose,plus,plus,plus,plus,loose⟩ =
    2600*(slack s.x + (3:ℕ)*gap) * (2600*(slack s.w + (3:ℕ)*gap) * ((219621790880407397732828888115268817861409544830416228806446312062976000000:ℝ) * offer 2 3 (values edge s))) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [slack s.x,slack s.w] 3 (values edge s))).trans
    (scale_value (offer 2 3 (values edge s)) (slack s.x) (slack s.w))

theorem represented (s : Points) : Rep 640 s.list 14 20199420469517564224942487356301403090720725129088208462471600906463885975431923470344126464 wide
    ((priceScale:ℝ) * market s ⟨loose,plus,plus,plus,plus,loose⟩) := by
  have r0 := basket2_rep s
  have r1 := r0.edgeStep (X:=s.w) 3 5 rfl (by decide) step0_ok
  have r2 := r1.edgeStep (X:=s.x) 3 0 rfl (by decide) step1_ok
  have t := Unsigned.widen_rep r2 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P6
