import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G3
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M1 : List Nat := creditMat% 3 1 202
noncomputable def M1_root : List D4.Gram.Root := creditRoot% 3 1 190 397
def M1_params : D4.Gram.Params := ⟨171,202,6277101735386680763835789423207666416102355444464034512896,190,397⟩
theorem M1_shape : M1_params.size M1 M1_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G3
