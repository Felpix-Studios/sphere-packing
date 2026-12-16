import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G10
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M4 : List Nat := creditMat% 10 4 202
noncomputable def M4_root : List D4.Gram.Root := creditRoot% 10 4 188 389
def M4_params : D4.Gram.Params := ⟨40,202,6277101735386680763835789423207666416102355444464034512896,188,389⟩
theorem M4_shape : M4_params.size M4 M4_root = true := by decide +kernel
theorem M4_part0 : D4.Gram.block M4_params M4 M4_root 0 4 = true := by decide +kernel
theorem M4_part4 : D4.Gram.block M4_params M4 M4_root 4 4 = true := by decide +kernel
theorem M4_part8 : D4.Gram.block M4_params M4 M4_root 8 4 = true := by decide +kernel
theorem M4_part12 : D4.Gram.block M4_params M4 M4_root 12 4 = true := by decide +kernel
theorem M4_part16 : D4.Gram.block M4_params M4 M4_root 16 4 = true := by decide +kernel
theorem M4_part20 : D4.Gram.block M4_params M4 M4_root 20 4 = true := by decide +kernel
theorem M4_part24 : D4.Gram.block M4_params M4 M4_root 24 4 = true := by decide +kernel
theorem M4_part28 : D4.Gram.block M4_params M4 M4_root 28 4 = true := by decide +kernel
theorem M4_part32 : D4.Gram.block M4_params M4 M4_root 32 4 = true := by decide +kernel
theorem M4_part36 : D4.Gram.block M4_params M4 M4_root 36 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G10
