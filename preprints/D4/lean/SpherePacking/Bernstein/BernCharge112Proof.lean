import BernCharge112
import BernCheckProof
namespace D4.BernBlock.BernCharge112
theorem panelValid : D4.BernBlock.Valid 812 .x 40000 ⟨-39600, 20000⟩ ⟨-39600, 20000⟩ ⟨20000, 20001⟩ (q) :=
  D4.BernBlock.Task.Closed.wide (w:=62) (by decide) (by decide) panelChecked
#print axioms panelValid

end D4.BernBlock.BernCharge112
