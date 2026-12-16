import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G8
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M1 : List Nat := creditMat% 8 1 202
noncomputable def M1_root : List D4.Gram.Root := creditRoot% 8 1 189 385
def M1_params : D4.Gram.Params := ⟨4,202,6277101735386680763835789423207666416102355444464034512896,189,385⟩
theorem M1_shape : M1_params.size M1 M1_root = true := by decide +kernel
theorem M1_part0 : D4.Gram.block M1_params M1 M1_root 0 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G8
