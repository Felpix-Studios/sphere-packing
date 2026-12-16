import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G2
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M3 : List Nat := creditMat% 2 3 202
noncomputable def M3_root : List D4.Gram.Root := creditRoot% 2 3 192 400
def M3_params : D4.Gram.Params := ⟨95,202,6277101735386680763835789423207666416102355444464034512896,192,400⟩
theorem M3_shape : M3_params.size M3 M3_root = true := by decide +kernel
theorem M3_part0 : D4.Gram.block M3_params M3 M3_root 0 4 = true := by decide +kernel
theorem M3_part4 : D4.Gram.block M3_params M3 M3_root 4 4 = true := by decide +kernel
theorem M3_part8 : D4.Gram.block M3_params M3 M3_root 8 4 = true := by decide +kernel
theorem M3_part12 : D4.Gram.block M3_params M3 M3_root 12 4 = true := by decide +kernel
theorem M3_part16 : D4.Gram.block M3_params M3 M3_root 16 4 = true := by decide +kernel
theorem M3_part20 : D4.Gram.block M3_params M3 M3_root 20 4 = true := by decide +kernel
theorem M3_part24 : D4.Gram.block M3_params M3 M3_root 24 4 = true := by decide +kernel
theorem M3_part28 : D4.Gram.block M3_params M3 M3_root 28 4 = true := by decide +kernel
theorem M3_part32 : D4.Gram.block M3_params M3 M3_root 32 4 = true := by decide +kernel
theorem M3_part36 : D4.Gram.block M3_params M3 M3_root 36 4 = true := by decide +kernel
theorem M3_part40 : D4.Gram.block M3_params M3 M3_root 40 4 = true := by decide +kernel
theorem M3_part44 : D4.Gram.block M3_params M3 M3_root 44 4 = true := by decide +kernel
theorem M3_part48 : D4.Gram.block M3_params M3 M3_root 48 4 = true := by decide +kernel
theorem M3_part52 : D4.Gram.block M3_params M3 M3_root 52 4 = true := by decide +kernel
theorem M3_part56 : D4.Gram.block M3_params M3 M3_root 56 4 = true := by decide +kernel
theorem M3_part60 : D4.Gram.block M3_params M3 M3_root 60 4 = true := by decide +kernel
theorem M3_part64 : D4.Gram.block M3_params M3 M3_root 64 4 = true := by decide +kernel
theorem M3_part68 : D4.Gram.block M3_params M3 M3_root 68 4 = true := by decide +kernel
theorem M3_part72 : D4.Gram.block M3_params M3 M3_root 72 4 = true := by decide +kernel
theorem M3_part76 : D4.Gram.block M3_params M3 M3_root 76 4 = true := by decide +kernel
theorem M3_part80 : D4.Gram.block M3_params M3 M3_root 80 4 = true := by decide +kernel
theorem M3_part84 : D4.Gram.block M3_params M3 M3_root 84 4 = true := by decide +kernel
theorem M3_part88 : D4.Gram.block M3_params M3 M3_root 88 4 = true := by decide +kernel
theorem M3_part92 : D4.Gram.block M3_params M3 M3_root 92 3 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G2
