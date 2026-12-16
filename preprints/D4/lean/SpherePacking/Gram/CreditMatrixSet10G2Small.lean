import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G10
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 10 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 10 2 186 386
def M2_params : D4.Gram.Params := ⟨63,202,6277101735386680763835789423207666416102355444464034512896,186,386⟩
theorem M2_shape : M2_params.size M2 M2_root = true := by decide +kernel
theorem M2_part0 : D4.Gram.block M2_params M2 M2_root 0 4 = true := by decide +kernel
theorem M2_part4 : D4.Gram.block M2_params M2 M2_root 4 4 = true := by decide +kernel
theorem M2_part8 : D4.Gram.block M2_params M2 M2_root 8 4 = true := by decide +kernel
theorem M2_part12 : D4.Gram.block M2_params M2 M2_root 12 4 = true := by decide +kernel
theorem M2_part16 : D4.Gram.block M2_params M2 M2_root 16 4 = true := by decide +kernel
theorem M2_part20 : D4.Gram.block M2_params M2 M2_root 20 4 = true := by decide +kernel
theorem M2_part24 : D4.Gram.block M2_params M2 M2_root 24 4 = true := by decide +kernel
theorem M2_part28 : D4.Gram.block M2_params M2 M2_root 28 4 = true := by decide +kernel
theorem M2_part32 : D4.Gram.block M2_params M2 M2_root 32 4 = true := by decide +kernel
theorem M2_part36 : D4.Gram.block M2_params M2 M2_root 36 4 = true := by decide +kernel
theorem M2_part40 : D4.Gram.block M2_params M2 M2_root 40 4 = true := by decide +kernel
theorem M2_part44 : D4.Gram.block M2_params M2 M2_root 44 4 = true := by decide +kernel
theorem M2_part48 : D4.Gram.block M2_params M2 M2_root 48 4 = true := by decide +kernel
theorem M2_part52 : D4.Gram.block M2_params M2 M2_root 52 4 = true := by decide +kernel
theorem M2_part56 : D4.Gram.block M2_params M2 M2_root 56 4 = true := by decide +kernel
theorem M2_part60 : D4.Gram.block M2_params M2 M2_root 60 3 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G10
