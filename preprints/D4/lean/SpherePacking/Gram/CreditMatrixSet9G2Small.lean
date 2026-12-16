import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G9
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 9 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 9 2 189 394
def M2_params : D4.Gram.Params := ⟨124,202,6277101735386680763835789423207666416102355444464034512896,189,394⟩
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
theorem M2_part60 : D4.Gram.block M2_params M2 M2_root 60 4 = true := by decide +kernel
theorem M2_part64 : D4.Gram.block M2_params M2 M2_root 64 4 = true := by decide +kernel
theorem M2_part68 : D4.Gram.block M2_params M2 M2_root 68 4 = true := by decide +kernel
theorem M2_part72 : D4.Gram.block M2_params M2 M2_root 72 4 = true := by decide +kernel
theorem M2_part76 : D4.Gram.block M2_params M2 M2_root 76 4 = true := by decide +kernel
theorem M2_part80 : D4.Gram.block M2_params M2 M2_root 80 4 = true := by decide +kernel
theorem M2_part84 : D4.Gram.block M2_params M2 M2_root 84 4 = true := by decide +kernel
theorem M2_part88 : D4.Gram.block M2_params M2 M2_root 88 4 = true := by decide +kernel
theorem M2_part92 : D4.Gram.block M2_params M2 M2_root 92 4 = true := by decide +kernel
theorem M2_part96 : D4.Gram.block M2_params M2 M2_root 96 4 = true := by decide +kernel
theorem M2_part100 : D4.Gram.block M2_params M2 M2_root 100 4 = true := by decide +kernel
theorem M2_part104 : D4.Gram.block M2_params M2 M2_root 104 4 = true := by decide +kernel
theorem M2_part108 : D4.Gram.block M2_params M2 M2_root 108 4 = true := by decide +kernel
theorem M2_part112 : D4.Gram.block M2_params M2 M2_root 112 4 = true := by decide +kernel
theorem M2_part116 : D4.Gram.block M2_params M2 M2_root 116 4 = true := by decide +kernel
theorem M2_part120 : D4.Gram.block M2_params M2 M2_root 120 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G9
