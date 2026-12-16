import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G3
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M4 : List Nat := creditMat% 3 4 202
noncomputable def M4_root : List D4.Gram.Root := creditRoot% 3 4 193 402
def M4_params : D4.Gram.Params := ⟨120,202,6277101735386680763835789423207666416102355444464034512896,193,402⟩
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
theorem M4_part40 : D4.Gram.block M4_params M4 M4_root 40 4 = true := by decide +kernel
theorem M4_part44 : D4.Gram.block M4_params M4 M4_root 44 4 = true := by decide +kernel
theorem M4_part48 : D4.Gram.block M4_params M4 M4_root 48 4 = true := by decide +kernel
theorem M4_part52 : D4.Gram.block M4_params M4 M4_root 52 4 = true := by decide +kernel
theorem M4_part56 : D4.Gram.block M4_params M4 M4_root 56 4 = true := by decide +kernel
theorem M4_part60 : D4.Gram.block M4_params M4 M4_root 60 4 = true := by decide +kernel
theorem M4_part64 : D4.Gram.block M4_params M4 M4_root 64 4 = true := by decide +kernel
theorem M4_part68 : D4.Gram.block M4_params M4 M4_root 68 4 = true := by decide +kernel
theorem M4_part72 : D4.Gram.block M4_params M4 M4_root 72 4 = true := by decide +kernel
theorem M4_part76 : D4.Gram.block M4_params M4 M4_root 76 4 = true := by decide +kernel
theorem M4_part80 : D4.Gram.block M4_params M4 M4_root 80 4 = true := by decide +kernel
theorem M4_part84 : D4.Gram.block M4_params M4 M4_root 84 4 = true := by decide +kernel
theorem M4_part88 : D4.Gram.block M4_params M4 M4_root 88 4 = true := by decide +kernel
theorem M4_part92 : D4.Gram.block M4_params M4 M4_root 92 4 = true := by decide +kernel
theorem M4_part96 : D4.Gram.block M4_params M4 M4_root 96 4 = true := by decide +kernel
theorem M4_part100 : D4.Gram.block M4_params M4 M4_root 100 4 = true := by decide +kernel
theorem M4_part104 : D4.Gram.block M4_params M4 M4_root 104 4 = true := by decide +kernel
theorem M4_part108 : D4.Gram.block M4_params M4 M4_root 108 4 = true := by decide +kernel
theorem M4_part112 : D4.Gram.block M4_params M4 M4_root 112 4 = true := by decide +kernel
theorem M4_part116 : D4.Gram.block M4_params M4 M4_root 116 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G3
