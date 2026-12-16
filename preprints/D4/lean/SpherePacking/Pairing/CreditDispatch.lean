import CreditPanel0
import CreditPanel1
import CreditPanel2
import CreditPanel3
import CreditPanel4
import CreditPanel5
import CreditPanel6
import CreditPanel7
import CreditPanel8
import CreditPanel9
import CreditPanel10
import CreditPanel11
import CreditPanel12
import CreditPanel13
import CreditPanel14
import CreditPanel15
import CreditPanel16
import CreditPanel17
import CreditPanel18

namespace D4.Pin.Charge.Quartet.Trade
open Seed Seed.Spectral Band
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
noncomputable section

theorem prices : ∀ t ∈ cases19, pricedAt t := by
  intro t h
  simp only [cases19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P0.bound
  · exact P1.bound
  · exact P2.bound
  · exact P3.bound
  · exact P4.bound
  · exact P5.bound
  · exact P6.bound
  · exact P7.bound
  · exact P8.bound
  · exact P9.bound
  · exact P10.bound
  · exact P11.bound
  · exact P12.bound
  · exact P13.bound
  · exact P14.bound
  · exact P15.bound
  · exact P16.bound
  · exact P17.bound
  · exact P18.bound

#print axioms prices
end
end D4.Pin.Charge.Quartet.Trade
