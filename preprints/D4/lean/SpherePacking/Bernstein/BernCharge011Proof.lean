import BernCharge011
import BernCheckProof
namespace D4.BernBlock.BernCharge011
theorem panelValid : D4.BernBlock.Valid 698 .x 40000 ⟨-40000, -39600⟩ ⟨-39600, 20000⟩ ⟨-39600, 20000⟩ (q) :=
  D4.BernBlock.Task.Closed.wide (w:=62) (by decide) (by decide) panelChecked
#print axioms panelValid

end D4.BernBlock.BernCharge011
