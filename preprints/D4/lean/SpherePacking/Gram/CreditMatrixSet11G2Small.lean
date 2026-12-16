import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G11
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M2 : List Nat := creditMat% 11 2 202
noncomputable def M2_root : List D4.Gram.Root := creditRoot% 11 2 160 329
def M2_params : D4.Gram.Params := ⟨11,202,22300745198530623141535718272648361505980416,160,329⟩
theorem M2_shape : M2_params.size M2 M2_root = true := by decide +kernel
theorem M2_part0 : D4.Gram.block M2_params M2 M2_root 0 4 = true := by decide +kernel
theorem M2_part4 : D4.Gram.block M2_params M2 M2_root 4 4 = true := by decide +kernel
theorem M2_part8 : D4.Gram.block M2_params M2 M2_root 8 3 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G11
