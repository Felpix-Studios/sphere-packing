import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G10
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M0 : List Nat := creditMat% 10 0 202
noncomputable def M0_root : List D4.Gram.Root := creditRoot% 10 0 187 384
def M0_params : D4.Gram.Params := ⟨13,202,6277101735386680763835789423207666416102355444464034512896,187,384⟩
theorem M0_shape : M0_params.size M0 M0_root = true := by decide +kernel
theorem M0_part0 : D4.Gram.block M0_params M0 M0_root 0 4 = true := by decide +kernel
theorem M0_part4 : D4.Gram.block M0_params M0 M0_root 4 4 = true := by decide +kernel
theorem M0_part8 : D4.Gram.block M0_params M0 M0_root 8 4 = true := by decide +kernel
theorem M0_part12 : D4.Gram.block M0_params M0 M0_root 12 1 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G10
