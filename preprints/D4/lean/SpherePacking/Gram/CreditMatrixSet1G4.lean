import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M4 : List Nat := creditMat% 1 4 202
noncomputable def M4_root : List D4.Gram.Root := creditRoot% 1 4 195 408
def M4_params : D4.Gram.Params := ⟨195,202,6277101735386680763835789423207666416102355444464034512896,195,408⟩
theorem M4_shape : M4_params.size M4 M4_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
