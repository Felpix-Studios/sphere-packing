import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M1 : List Nat := creditMat% 1 1 202
noncomputable def M1_root : List D4.Gram.Root := creditRoot% 1 1 193 405
def M1_params : D4.Gram.Params := ⟨312,202,6277101735386680763835789423207666416102355444464034512896,193,405⟩
theorem M1_shape : M1_params.size M1 M1_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
