import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G3
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 3 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 3 2 191 400
def M2_params : D4.Gram.Params := ⟨228,202,6277101735386680763835789423207666416102355444464034512896,191,400⟩
theorem M2_shape : M2_params.size M2 M2_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G3
