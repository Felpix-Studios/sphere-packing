import BernCharge112Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge112

theorem checked112 :
    compare 2048 812 q den 1 1 2 smoothTab = true := by decide +kernel

theorem panel112 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 1 1 2 :=
  bound h checked112 panelValid

#print axioms checked112
#print axioms panel112
end D4.Credit.Triple.Charge
