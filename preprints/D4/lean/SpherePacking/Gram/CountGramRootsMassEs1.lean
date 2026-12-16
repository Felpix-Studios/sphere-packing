import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramMassEs1
noncomputable section
def P0 : Gram.Params := ⟨120,202,1,96,208⟩
def Z0 : List Gram.Root := gramRoot% "MassEs1" 0 120 1 96 208
def P1 : Gram.Params := ⟨57,202,1,88,190⟩
def Z1 : List Gram.Root := gramRoot% "MassEs1" 1 57 1 88 190
def P2 : Gram.Params := ⟨171,202,1,95,207⟩
def Z2 : List Gram.Root := gramRoot% "MassEs1" 2 171 1 95 207
def P3 : Gram.Params := ⟨228,202,1,93,204⟩
def Z3 : List Gram.Root := gramRoot% "MassEs1" 3 228 1 93 204
def P4 : Gram.Params := ⟨171,202,1,89,195⟩
def Z4 : List Gram.Root := gramRoot% "MassEs1" 4 171 1 89 195
end
end D4.Seed.GramMassEs1
