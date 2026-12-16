import CreditOffers

namespace D4.Pin.Charge.Quartet.Trade.P18
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

def step0 : ℤ := quoteEdge% 320 169617318218724895639996560071320177519438454100059419979674195324091498496 4 0 4 basket5
theorem step0_ok : MatchPrice.edge 320 169617318218724895639996560071320177519438454100059419979674195324091498496 4 0 4 basket5 = step0 := by decide +kernel

def step1 : ℤ := quoteEdge% 320 882010054737369457327982112370864923101079961320308983894305815685275792179200 6 0 3 step0
theorem step1_ok : MatchPrice.edge 320 882010054737369457327982112370864923101079961320308983894305815685275792179200 6 0 3 step0 = step1 := by decide +kernel

def step2 : ℤ := quoteEdge% 320 4586452284634321178105506984328497600125615798865606716250390241563434119331840000 8 0 2 step1
theorem step2_ok : MatchPrice.edge 320 4586452284634321178105506984328497600125615798865606716250390241563434119331840000 8 0 2 step1 = step2 := by decide +kernel

def step3 : ℤ := quoteEdge% 320 23849551880098470126148636318508187520653202154101154924502029256129857420525568000000 10 0 1 step2
theorem step3_ok : MatchPrice.edge 320 23849551880098470126148636318508187520653202154101154924502029256129857420525568000000 10 0 1 step2 = step3 := by decide +kernel

def step4 : ℤ := quoteEdge% 320 124017669776512044655972908856242575107396651201326005607410552131875258586732953600000000 12 0 0 step3
theorem step4_ok : MatchPrice.edge 320 124017669776512044655972908856242575107396651201326005607410552131875258586732953600000000 12 0 0 step3 = step4 := by decide +kernel

def wide : ℤ := widenWord% 320 640 644891882837862632211059126052461390558462586246895229158534871085751344651011358720000000000 14 step4
theorem wide_ok : Unsigned.widen 320 640 644891882837862632211059126052461390558462586246895229158534871085751344651011358720000000000 6 14 step4 = wide := by decide +kernel

theorem scale_cast : (priceScale:ℝ) = 2600*(2600*(2600*(2600*(2600*((12495550232157908382614297230044880397212650479654997087303499776:ℝ)))))) := by
  have h : priceScale = 2600*(2600*(2600*(2600*(2600*(12495550232157908382614297230044880397212650479654997087303499776))))) := by decide +kernel
  simp only [h,Nat.cast_mul,Nat.cast_ofNat]

theorem scale_order (k a x y z u v : ℝ) :
    (2600*(2600*(2600*(2600*(2600*(k)))))) * (weight 0 [x,y,z,u,v] * a) = 2600*(x + (0:ℕ)*gap) * (2600*(y + (0:ℕ)*gap) * (2600*(z + (0:ℕ)*gap) * (2600*(u + (0:ℕ)*gap) * (2600*(v + (0:ℕ)*gap) * (k * a))))) := by
  simp only [weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one]
  ac_rfl

theorem scale_value (a x y z u v : ℝ) :
    (priceScale:ℝ) * (weight 0 [x,y,z,u,v] * a) = 2600*(x + (0:ℕ)*gap) * (2600*(y + (0:ℕ)*gap) * (2600*(z + (0:ℕ)*gap) * (2600*(u + (0:ℕ)*gap) * (2600*(v + (0:ℕ)*gap) * ((12495550232157908382614297230044880397212650479654997087303499776:ℝ) * a))))) := by
  rw [scale_cast]
  exact scale_order 12495550232157908382614297230044880397212650479654997087303499776 a x y z u v

theorem value (s : Points) : (priceScale:ℝ) * market s ⟨loose,loose,loose,loose,loose,plus⟩ =
    2600*(slack s.x + (0:ℕ)*gap) * (2600*(slack s.y + (0:ℕ)*gap) * (2600*(slack s.z + (0:ℕ)*gap) * (2600*(slack s.u + (0:ℕ)*gap) * (2600*(slack s.v + (0:ℕ)*gap) * ((12495550232157908382614297230044880397212650479654997087303499776:ℝ) * offer 5 0 (values edge s)))))) :=
  (congrArg (fun q : ℝ => (priceScale:ℝ)*q)
    (offer_eq [slack s.x,slack s.y,slack s.z,slack s.u,slack s.v] 0 (values edge s))).trans
    (scale_value (offer 5 0 (values edge s)) (slack s.x) (slack s.y) (slack s.z) (slack s.u) (slack s.v))

theorem represented (s : Points) : Rep 640 s.list 14 644891882837862632211059126052461390558462586246895229158534871085751344651011358720000000000 wide
    ((priceScale:ℝ) * market s ⟨loose,loose,loose,loose,loose,plus⟩) := by
  have r0 := basket5_rep s
  have r1 := r0.edgeStep (X:=s.v) 0 4 rfl (by decide) step0_ok
  have r2 := r1.edgeStep (X:=s.u) 0 3 rfl (by decide) step1_ok
  have r3 := r2.edgeStep (X:=s.z) 0 2 rfl (by decide) step2_ok
  have r4 := r3.edgeStep (X:=s.y) 0 1 rfl (by decide) step3_ok
  have r5 := r4.edgeStep (X:=s.x) 0 0 rfl (by decide) step4_ok
  have t := Unsigned.widen_rep r5 (by decide) 640
  rw [value,←wide_ok]
  exact t

#print axioms represented
end
end D4.Pin.Charge.Quartet.Trade.P18
