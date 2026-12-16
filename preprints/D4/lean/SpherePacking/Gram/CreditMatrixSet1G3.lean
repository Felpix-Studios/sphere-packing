import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M3 : List Nat := creditMat% 1 3 202
noncomputable def M3_root : List D4.Gram.Root := creditRoot% 1 3 194 407
def M3_params : D4.Gram.Params := ⟨292,202,6277101735386680763835789423207666416102355444464034512896,194,407⟩
theorem M3_shape : M3_params.size M3 M3_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
