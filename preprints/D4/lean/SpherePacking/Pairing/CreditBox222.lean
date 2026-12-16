import BernCharge222Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge222

theorem checked222 :
    compare 2048 802 q den 2 2 2 smoothTab = true := by decide +kernel

theorem panel222 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 2 2 2 :=
  bound h checked222 panelValid

#print axioms checked222
#print axioms panel222
end D4.Credit.Triple.Charge
