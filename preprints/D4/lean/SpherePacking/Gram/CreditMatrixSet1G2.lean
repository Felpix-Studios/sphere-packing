import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 1 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 1 2 195 410
def M2_params : D4.Gram.Params := ⟨395,202,6277101735386680763835789423207666416102355444464034512896,195,410⟩
theorem M2_shape : M2_params.size M2 M2_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
