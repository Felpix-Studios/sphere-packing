import CountGramDataMassEs1
import CountGramRootsMassEs1
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
namespace D4.Seed.GramMassEs1
theorem G0_part0 : Gram.block P0 G0 Z0 0 30 = true := by decide +kernel
#print axioms G0_part0
theorem G0_part30 : Gram.block P0 G0 Z0 30 30 = true := by decide +kernel
#print axioms G0_part30
theorem G0_part60 : Gram.block P0 G0 Z0 60 30 = true := by decide +kernel
#print axioms G0_part60
theorem G0_part90 : Gram.block P0 G0 Z0 90 30 = true := by decide +kernel
#print axioms G0_part90
theorem G1_part0 : Gram.block P1 G1 Z1 0 32 = true := by decide +kernel
#print axioms G1_part0
theorem G1_part32 : Gram.block P1 G1 Z1 32 25 = true := by decide +kernel
#print axioms G1_part32
theorem G2_part0 : Gram.block P2 G2 Z2 0 21 = true := by decide +kernel
#print axioms G2_part0
theorem G2_part21 : Gram.block P2 G2 Z2 21 21 = true := by decide +kernel
#print axioms G2_part21
theorem G2_part42 : Gram.block P2 G2 Z2 42 21 = true := by decide +kernel
#print axioms G2_part42
theorem G2_part63 : Gram.block P2 G2 Z2 63 21 = true := by decide +kernel
#print axioms G2_part63
theorem G2_part84 : Gram.block P2 G2 Z2 84 21 = true := by decide +kernel
#print axioms G2_part84
theorem G2_part105 : Gram.block P2 G2 Z2 105 21 = true := by decide +kernel
#print axioms G2_part105
theorem G2_part126 : Gram.block P2 G2 Z2 126 21 = true := by decide +kernel
#print axioms G2_part126
theorem G2_part147 : Gram.block P2 G2 Z2 147 21 = true := by decide +kernel
#print axioms G2_part147
theorem G2_part168 : Gram.block P2 G2 Z2 168 3 = true := by decide +kernel
#print axioms G2_part168
theorem G3_part0 : Gram.block P3 G3 Z3 0 15 = true := by decide +kernel
#print axioms G3_part0
theorem G3_part15 : Gram.block P3 G3 Z3 15 15 = true := by decide +kernel
#print axioms G3_part15
theorem G3_part30 : Gram.block P3 G3 Z3 30 15 = true := by decide +kernel
#print axioms G3_part30
end D4.Seed.GramMassEs1
