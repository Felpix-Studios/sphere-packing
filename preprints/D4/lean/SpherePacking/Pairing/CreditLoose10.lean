import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P10
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def step0 : ℤ := quoteEdge% 320 286873939920647634720821822045183887558803776857884597071042946225831275497783296 8 2 5 basket3
theorem step0_ok : MatchPrice.edge 320 286873939920647634720821822045183887558803776857884597071042946225831275497783296 8 2 5 basket3 = step0 := by decide +kernel

def step1 : ℤ := quoteEdge% 320 1492318235467208995817715118279046583080897247214715673963565406266774295139468705792 10 2 4 step0
theorem step1_ok : MatchPrice.edge 320 1492318235467208995817715118279046583080897247214715673963565406266774295139468705792 10 2 4 step0 = step1 := by decide +kernel

def step2 : ℤ := quoteEdge% 320 7763039460900421196243754045287600325186827480010950935958467243399759883315516207529984 12 2 1 step1
theorem step2_ok : MatchPrice.edge 320 7763039460900421196243754045287600325186827480010950935958467243399759883315516207529984 12 2 1 step1 = step2 := by decide +kernel

def wide : ℤ := widenWord% 320 640 40383331275603991062860008543586096891621876551016966768855946600165550913007315311570976768 14 step2
theorem wide_ok : Unsigned.widen 320 640 40383331275603991062860008543586096891621876551016966768855946600165550913007315311570976768 6 14 step2 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = 2600*(2600*(2600*((84469919569387460666472649275103391485157517242467780310171658485760000:ℝ)))) := by
  have h : priceScale = 2600*(2600*(2600*(84469919569387460666472649275103391485157517242467780310171658485760000))) := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a y v w : ℝ) :
    (2600*(2600*(2600*(k)))) * (weight 2 [y,v,w] * a) = 2600*(y + (2:ℕ)*gap) * (2600*(v + (2:ℕ)*gap) * (2600*(w + (2:ℕ)*gap) * (k * a))) := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]
  ac_rfl

theorem scale_value (a y v w : ℝ) :
    (priceScale:ℝ) * (weight 2 [y,v,w] * a) = 2600*(y + (2:ℕ)*gap) * (2600*(v + (2:ℕ)*gap) * (2600*(w + (2:ℕ)*gap) * ((84469919569387460666472649275103391485157517242467780310171658485760000:ℝ) * a))) := by
  rw [scale_cast]
  exact scale_order 84469919569387460666472649275103391485157517242467780310171658485760000 a y v w

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨minus,loose,plus,plus,loose,loose⟩ =
    2600*(slack s.y + (2:ℕ)*gap) * (2600*(slack s.v + (2:ℕ)*gap) * (2600*(slack s.w + (2:ℕ)*gap) * ((84469919569387460666472649275103391485157517242467780310171658485760000:ℝ) * offer 3 2 (values edge s)))) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [slack s.y,slack s.v,slack s.w] 2 (values edge s))).trans
    (scale_value (offer 3 2 (values edge s)) (slack s.y) (slack s.v) (slack s.w))

theorem represented (s : Points) : Rep 640 s.list 14 40383331275603991062860008543586096891621876551016966768855946600165550913007315311570976768 wide
    ((priceScale:ℝ) * market s ⟨minus,loose,plus,plus,loose,loose⟩) := by
  have r0 := basket3_rep s
  have r1 := r0.edgeStep (X:=s.w) 2 5 rfl (by decide) step0_ok
  have r2 := r1.edgeStep (X:=s.v) 2 4 rfl (by decide) step1_ok
  have r3 := r2.edgeStep (X:=s.y) 2 1 rfl (by decide) step2_ok
  have t := Unsigned.widen_rep r3 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P10
