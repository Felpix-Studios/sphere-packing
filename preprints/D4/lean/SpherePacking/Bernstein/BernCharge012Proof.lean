import BernCharge012
import BernCheckProof
namespace D4.BernBlock.BernCharge012
theorem panelValid : D4.BernBlock.Valid 812 .x 40000 ⟨-40000, -39600⟩ ⟨-39600, 20000⟩ ⟨20000, 20001⟩ (q) :=
  D4.BernBlock.Task.Closed.wide (w:=62) (by decide) (by decide) panelChecked
#print axioms panelValid

end D4.BernBlock.BernCharge012
