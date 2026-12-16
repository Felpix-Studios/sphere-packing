import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P15
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def step0 : ℤ := quoteEdge% 320 110420874160389907061637760606429435565154433619138682406767901155983565520896 6 1 5 basket4
theorem step0_ok : MatchPrice.edge 320 110420874160389907061637760606429435565154433619138682406767901155983565520896 6 1 5 basket4 = step0 := by decide +kernel

def step1 : ℤ := quoteEdge% 320 574298966508187906627577992914039494374368209253140287197599853912270524274180096 8 1 3 step0
theorem step1_ok : MatchPrice.edge 320 574298966508187906627577992914039494374368209253140287197599853912270524274180096 8 1 3 step0 = step1 := by decide +kernel

def step2 : ℤ := quoteEdge% 320 2986928924809085302370033141145919410241089056325582633714716840197718996750010679296 10 1 2 step1
theorem step2_ok : MatchPrice.edge 320 2986928924809085302370033141145919410241089056325582633714716840197718996750010679296 10 1 2 step1 = step2 := by decide +kernel

def step3 : ℤ := quoteEdge% 320 15535017337932052657626542367099926852663904181949355277950242285868336502096805543018496 12 1 1 step2
theorem step3_ok : MatchPrice.edge 320 15535017337932052657626542367099926852663904181949355277950242285868336502096805543018496 12 1 1 step2 = step3 := by decide +kernel

def wide : ℤ := widenWord% 320 640 80797625174584605872315646851286719560704965650318596800619210128801218147405485629239197696 14 step3
theorem wide_ok : Unsigned.widen 320 640 80797625174584605872315646851286719560704965650318596800619210128801218147405485629239197696 6 14 step3 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = 2600*(2600*(2600*(2600*((32488430603610561794797172798116689032752891247102992426989099417600:ℝ))))) := by
  have h : priceScale = 2600*(2600*(2600*(2600*(32488430603610561794797172798116689032752891247102992426989099417600)))) := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a y z u w : ℝ) :
    (2600*(2600*(2600*(2600*(k))))) * (weight 1 [y,z,u,w] * a) = 2600*(y + (1:ℕ)*gap) * (2600*(z + (1:ℕ)*gap) * (2600*(u + (1:ℕ)*gap) * (2600*(w + (1:ℕ)*gap) * (k * a)))) := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]
  ac_rfl

theorem scale_value (a y z u w : ℝ) :
    (priceScale:ℝ) * (weight 1 [y,z,u,w] * a) = 2600*(y + (1:ℕ)*gap) * (2600*(z + (1:ℕ)*gap) * (2600*(u + (1:ℕ)*gap) * (2600*(w + (1:ℕ)*gap) * ((32488430603610561794797172798116689032752891247102992426989099417600:ℝ) * a)))) := by
  rw [scale_cast]
  exact scale_order 32488430603610561794797172798116689032752891247102992426989099417600 a y z u w

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨minus,loose,loose,loose,plus,loose⟩ =
    2600*(slack s.y + (1:ℕ)*gap) * (2600*(slack s.z + (1:ℕ)*gap) * (2600*(slack s.u + (1:ℕ)*gap) * (2600*(slack s.w + (1:ℕ)*gap) * ((32488430603610561794797172798116689032752891247102992426989099417600:ℝ) * offer 4 1 (values edge s))))) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [slack s.y,slack s.z,slack s.u,slack s.w] 1 (values edge s))).trans
    (scale_value (offer 4 1 (values edge s)) (slack s.y) (slack s.z) (slack s.u) (slack s.w))

theorem represented (s : Points) : Rep 640 s.list 14 80797625174584605872315646851286719560704965650318596800619210128801218147405485629239197696 wide
    ((priceScale:ℝ) * market s ⟨minus,loose,loose,loose,plus,loose⟩) := by
  have r0 := basket4_rep s
  have r1 := r0.edgeStep (X:=s.w) 1 5 rfl (by decide) step0_ok
  have r2 := r1.edgeStep (X:=s.u) 1 3 rfl (by decide) step1_ok
  have r3 := r2.edgeStep (X:=s.z) 1 2 rfl (by decide) step2_ok
  have r4 := r3.edgeStep (X:=s.y) 1 1 rfl (by decide) step3_ok
  have t := Unsigned.widen_rep r4 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P15
