import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramMassOne
noncomputable section
def P0 : Gram.Params := ⟨195,202,1,99,216⟩
def Z0 : List Gram.Root := gramRoot% "MassOne" 0 195 1 99 216
def P1 : Gram.Params := ⟨103,202,1,93,202⟩
def Z1 : List Gram.Root := gramRoot% "MassOne" 1 103 1 93 202
def P2 : Gram.Params := ⟨292,202,1,96,211⟩
def Z2 : List Gram.Root := gramRoot% "MassOne" 2 292 1 96 211
def P3 : Gram.Params := ⟨395,202,1,97,214⟩
def Z3 : List Gram.Root := gramRoot% "MassOne" 3 395 1 97 214
def P4 : Gram.Params := ⟨312,202,1,95,209⟩
def Z4 : List Gram.Root := gramRoot% "MassOne" 4 312 1 95 209
end
end D4.Seed.GramMassOne
