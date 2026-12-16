import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G11
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M0 : List Nat := creditMat% 11 0 202
noncomputable def M0_root : List D4.Gram.Root := creditRoot% 11 0 160 330
def M0_params : D4.Gram.Params := ⟨12,202,22300745198530623141535718272648361505980416,160,330⟩
theorem M0_shape : M0_params.size M0 M0_root = true := by decide +kernel
theorem M0_part0 : D4.Gram.block M0_params M0 M0_root 0 4 = true := by decide +kernel
theorem M0_part4 : D4.Gram.block M0_params M0 M0_root 4 4 = true := by decide +kernel
theorem M0_part8 : D4.Gram.block M0_params M0 M0_root 8 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G11
