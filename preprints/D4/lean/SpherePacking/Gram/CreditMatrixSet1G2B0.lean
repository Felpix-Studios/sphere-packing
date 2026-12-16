import CreditMatrixSet1G2

namespace D4.Pin.Charge.Quartet.G1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40960
theorem M2_part0 : D4.Gram.block M2_params M2 M2_root 0 4 = true := by decide +kernel
theorem M2_part4 : D4.Gram.block M2_params M2 M2_root 4 4 = true := by decide +kernel
theorem M2_part8 : D4.Gram.block M2_params M2 M2_root 8 4 = true := by decide +kernel
theorem M2_part12 : D4.Gram.block M2_params M2 M2_root 12 4 = true := by decide +kernel
theorem M2_part16 : D4.Gram.block M2_params M2 M2_root 16 4 = true := by decide +kernel
theorem M2_part20 : D4.Gram.block M2_params M2 M2_root 20 4 = true := by decide +kernel
theorem M2_part24 : D4.Gram.block M2_params M2 M2_root 24 4 = true := by decide +kernel
theorem M2_part28 : D4.Gram.block M2_params M2 M2_root 28 4 = true := by decide +kernel
theorem M2_part32 : D4.Gram.block M2_params M2 M2_root 32 4 = true := by decide +kernel
end D4.Pin.Charge.Quartet.G1
