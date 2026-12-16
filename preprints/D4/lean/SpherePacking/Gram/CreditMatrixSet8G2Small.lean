import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G8
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 8 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 8 2 189 385
def M2_params : D4.Gram.Params := ⟨4,202,6277101735386680763835789423207666416102355444464034512896,189,385⟩
theorem M2_shape : M2_params.size M2 M2_root = true := by decide +kernel
theorem M2_part0 : D4.Gram.block M2_params M2 M2_root 0 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G8
