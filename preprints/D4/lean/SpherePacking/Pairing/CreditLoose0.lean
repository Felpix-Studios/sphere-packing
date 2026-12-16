import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P0
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def wide : ℤ := widenWord% 320 640 5047914170974138452207541538189765592748957384530271297305330027457725497029703612284010496 14 basket0
theorem wide_ok : Unsigned.widen 320 640 5047914170974138452207541538189765592748957384530271297305330027457725497029703612284010496 6 14 basket0 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = (1484643306351554008673923283659217208743128523053613706731577069545717760000000000:ℝ) := by
  have h : priceScale = 1484643306351554008673923283659217208743128523053613706731577069545717760000000000 := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a : ℝ) :
    (k) * (weight 5 [] * a) = k * a := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]

theorem scale_value (a : ℝ) :
    (priceScale:ℝ) * (weight 5 [] * a) = (1484643306351554008673923283659217208743128523053613706731577069545717760000000000:ℝ) * a := by
  rw [scale_cast]
  exact scale_order 1484643306351554008673923283659217208743128523053613706731577069545717760000000000 a

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨plus,plus,plus,plus,plus,plus⟩ =
    (1484643306351554008673923283659217208743128523053613706731577069545717760000000000:ℝ) * offer 0 5 (values edge s) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [] 5 (values edge s))).trans
    (scale_value (offer 0 5 (values edge s)))

theorem represented (s : Points) : Rep 640 s.list 14 5047914170974138452207541538189765592748957384530271297305330027457725497029703612284010496 wide
    ((priceScale:ℝ) * market s ⟨plus,plus,plus,plus,plus,plus⟩) := by
  have r0 := basket0_rep s
  have t := Unsigned.widen_rep r0 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P0
