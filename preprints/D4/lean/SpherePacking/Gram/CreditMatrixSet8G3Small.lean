import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G8
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M3 : List Nat := creditMat% 8 3 202
noncomputable def M3_root : List D4.Gram.Root := creditRoot% 8 3 190 387
def M3_params : D4.Gram.Params := ⟨5,202,6277101735386680763835789423207666416102355444464034512896,190,387⟩
theorem M3_shape : M3_params.size M3 M3_root = true := by decide +kernel
theorem M3_part0 : D4.Gram.block M3_params M3 M3_root 0 4 = true := by decide +kernel
theorem M3_part4 : D4.Gram.block M3_params M3 M3_root 4 1 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G8
