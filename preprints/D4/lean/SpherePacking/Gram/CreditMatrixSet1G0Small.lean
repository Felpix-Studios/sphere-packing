import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M0 : List Nat := creditMat% 1 0 202
noncomputable def M0_root : List D4.Gram.Root := creditRoot% 1 0 193 402
def M0_params : D4.Gram.Params := ⟨103,202,6277101735386680763835789423207666416102355444464034512896,193,402⟩
theorem M0_shape : M0_params.size M0 M0_root = true := by decide +kernel
theorem M0_part0 : D4.Gram.block M0_params M0 M0_root 0 4 = true := by decide +kernel
theorem M0_part4 : D4.Gram.block M0_params M0 M0_root 4 4 = true := by decide +kernel
theorem M0_part8 : D4.Gram.block M0_params M0 M0_root 8 4 = true := by decide +kernel
theorem M0_part12 : D4.Gram.block M0_params M0 M0_root 12 4 = true := by decide +kernel
theorem M0_part16 : D4.Gram.block M0_params M0 M0_root 16 4 = true := by decide +kernel
theorem M0_part20 : D4.Gram.block M0_params M0 M0_root 20 4 = true := by decide +kernel
theorem M0_part24 : D4.Gram.block M0_params M0 M0_root 24 4 = true := by decide +kernel
theorem M0_part28 : D4.Gram.block M0_params M0 M0_root 28 4 = true := by decide +kernel
theorem M0_part32 : D4.Gram.block M0_params M0 M0_root 32 4 = true := by decide +kernel
theorem M0_part36 : D4.Gram.block M0_params M0 M0_root 36 4 = true := by decide +kernel
theorem M0_part40 : D4.Gram.block M0_params M0 M0_root 40 4 = true := by decide +kernel
theorem M0_part44 : D4.Gram.block M0_params M0 M0_root 44 4 = true := by decide +kernel
theorem M0_part48 : D4.Gram.block M0_params M0 M0_root 48 4 = true := by decide +kernel
theorem M0_part52 : D4.Gram.block M0_params M0 M0_root 52 4 = true := by decide +kernel
theorem M0_part56 : D4.Gram.block M0_params M0 M0_root 56 4 = true := by decide +kernel
theorem M0_part60 : D4.Gram.block M0_params M0 M0_root 60 4 = true := by decide +kernel
theorem M0_part64 : D4.Gram.block M0_params M0 M0_root 64 4 = true := by decide +kernel
theorem M0_part68 : D4.Gram.block M0_params M0 M0_root 68 4 = true := by decide +kernel
theorem M0_part72 : D4.Gram.block M0_params M0 M0_root 72 4 = true := by decide +kernel
theorem M0_part76 : D4.Gram.block M0_params M0 M0_root 76 4 = true := by decide +kernel
theorem M0_part80 : D4.Gram.block M0_params M0 M0_root 80 4 = true := by decide +kernel
theorem M0_part84 : D4.Gram.block M0_params M0 M0_root 84 4 = true := by decide +kernel
theorem M0_part88 : D4.Gram.block M0_params M0 M0_root 88 4 = true := by decide +kernel
theorem M0_part92 : D4.Gram.block M0_params M0 M0_root 92 4 = true := by decide +kernel
theorem M0_part96 : D4.Gram.block M0_params M0 M0_root 96 4 = true := by decide +kernel
theorem M0_part100 : D4.Gram.block M0_params M0 M0_root 100 3 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
