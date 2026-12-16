import BernCharge111Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge111

theorem checked111 :
    compare 2048 697 q den 1 1 1 smoothTab = true := by decide +kernel

theorem panel111 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 1 1 1 :=
  bound h checked111 panelValid

#print axioms checked111
#print axioms panel111
end D4.Credit.Triple.Charge
