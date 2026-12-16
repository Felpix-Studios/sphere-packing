import CreditMatrixLit

namespace D4.Pin.Charge.Quartet.G3
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
noncomputable def M3 : List Nat := creditMat% 3 3 202
noncomputable def M3_root : List D4.Gram.Root := creditRoot% 3 3 192 401
def M3_params : D4.Gram.Params := ⟨171,202,6277101735386680763835789423207666416102355444464034512896,192,401⟩
theorem M3_shape : M3_params.size M3 M3_root = true := by decide +kernel
end D4.Pin.Charge.Quartet.G3
