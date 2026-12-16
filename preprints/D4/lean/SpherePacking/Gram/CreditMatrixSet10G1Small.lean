import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G10
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M1 : List Nat := creditMat% 10 1 202
noncomputable def M1_root : List D4.Gram.Root := creditRoot% 10 1 186 385
def M1_params : D4.Gram.Params := ⟨40,202,6277101735386680763835789423207666416102355444464034512896,186,385⟩
theorem M1_shape : M1_params.size M1 M1_root = true := by decide +kernel
theorem M1_part0 : D4.Gram.block M1_params M1 M1_root 0 4 = true := by decide +kernel
theorem M1_part4 : D4.Gram.block M1_params M1 M1_root 4 4 = true := by decide +kernel
theorem M1_part8 : D4.Gram.block M1_params M1 M1_root 8 4 = true := by decide +kernel
theorem M1_part12 : D4.Gram.block M1_params M1 M1_root 12 4 = true := by decide +kernel
theorem M1_part16 : D4.Gram.block M1_params M1 M1_root 16 4 = true := by decide +kernel
theorem M1_part20 : D4.Gram.block M1_params M1 M1_root 20 4 = true := by decide +kernel
theorem M1_part24 : D4.Gram.block M1_params M1 M1_root 24 4 = true := by decide +kernel
theorem M1_part28 : D4.Gram.block M1_params M1 M1_root 28 4 = true := by decide +kernel
theorem M1_part32 : D4.Gram.block M1_params M1 M1_root 32 4 = true := by decide +kernel
theorem M1_part36 : D4.Gram.block M1_params M1 M1_root 36 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G10
