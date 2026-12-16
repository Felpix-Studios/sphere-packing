import BernCharge012Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge012

theorem checked012 :
    compare 2048 812 q den 0 1 2 smoothTab = true := by decide +kernel

theorem panel012 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 0 1 2 :=
  bound h checked012 panelValid

#print axioms checked012
#print axioms panel012
end D4.Credit.Triple.Charge
