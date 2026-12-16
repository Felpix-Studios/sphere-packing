import CountGramDataMassDet4
import CountGramRootsMassDet4
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
namespace D4.Seed.GramMassDet4
theorem G0_part0 : Gram.block P0 G0 Z0 0 32 = true := by decide +kernel
#print axioms G0_part0
theorem G0_part32 : Gram.block P0 G0 Z0 32 32 = true := by decide +kernel
#print axioms G0_part32
theorem G0_part64 : Gram.block P0 G0 Z0 64 8 = true := by decide +kernel
#print axioms G0_part64
theorem G1_part0 : Gram.block P1 G1 Z1 0 29 = true := by decide +kernel
#print axioms G1_part0
theorem G2_part0 : Gram.block P2 G2 Z2 0 32 = true := by decide +kernel
#print axioms G2_part0
theorem G2_part32 : Gram.block P2 G2 Z2 32 32 = true := by decide +kernel
#print axioms G2_part32
theorem G2_part64 : Gram.block P2 G2 Z2 64 31 = true := by decide +kernel
#print axioms G2_part64
theorem G3_part0 : Gram.block P3 G3 Z3 0 29 = true := by decide +kernel
#print axioms G3_part0
theorem G3_part29 : Gram.block P3 G3 Z3 29 29 = true := by decide +kernel
#print axioms G3_part29
theorem G3_part58 : Gram.block P3 G3 Z3 58 29 = true := by decide +kernel
#print axioms G3_part58
theorem G3_part87 : Gram.block P3 G3 Z3 87 29 = true := by decide +kernel
#print axioms G3_part87
theorem G3_part116 : Gram.block P3 G3 Z3 116 8 = true := by decide +kernel
#print axioms G3_part116
theorem G4_part0 : Gram.block P4 G4 Z4 0 32 = true := by decide +kernel
#print axioms G4_part0
theorem G4_part32 : Gram.block P4 G4 Z4 32 32 = true := by decide +kernel
#print axioms G4_part32
theorem G4_part64 : Gram.block P4 G4 Z4 64 23 = true := by decide +kernel
#print axioms G4_part64
end D4.Seed.GramMassDet4
