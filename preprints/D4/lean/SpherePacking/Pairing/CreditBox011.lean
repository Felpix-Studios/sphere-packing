import BernCharge011Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge011

theorem checked011 :
    compare 2048 698 q den 0 1 1 smoothTab = true := by decide +kernel

theorem panel011 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 0 1 1 :=
  bound h checked011 panelValid

#print axioms checked011
#print axioms panel011
end D4.Credit.Triple.Charge
