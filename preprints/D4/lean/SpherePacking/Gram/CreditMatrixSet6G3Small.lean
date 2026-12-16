import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G6
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M3 : List Nat := creditMat% 6 3 202
noncomputable def M3_root : List D4.Gram.Root := creditRoot% 6 3 189 389
def M3_params : D4.Gram.Params := ⟨22,202,6277101735386680763835789423207666416102355444464034512896,189,389⟩
theorem M3_shape : M3_params.size M3 M3_root = true := by decide +kernel
theorem M3_part0 : D4.Gram.block M3_params M3 M3_root 0 4 = true := by decide +kernel
theorem M3_part4 : D4.Gram.block M3_params M3 M3_root 4 4 = true := by decide +kernel
theorem M3_part8 : D4.Gram.block M3_params M3 M3_root 8 4 = true := by decide +kernel
theorem M3_part12 : D4.Gram.block M3_params M3 M3_root 12 4 = true := by decide +kernel
theorem M3_part16 : D4.Gram.block M3_params M3 M3_root 16 4 = true := by decide +kernel
theorem M3_part20 : D4.Gram.block M3_params M3 M3_root 20 2 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G6
