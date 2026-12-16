import BernCharge122Proof
import CreditPanelData
import CreditScalarQ

namespace D4.Credit.Triple.Charge
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
open D4.BernBlock.BernCharge122

theorem checked122 :
    compare 2048 815 q den 1 2 2 smoothTab = true := by decide +kernel

theorem panel122 {F : D4.Tuple.Face} (h : smoothTab.Represents F) :
    D4.Pin.Charge.Panel.Bound F 1 2 2 :=
  bound h checked122 panelValid

#print axioms checked122
#print axioms panel122
end D4.Credit.Triple.Charge
