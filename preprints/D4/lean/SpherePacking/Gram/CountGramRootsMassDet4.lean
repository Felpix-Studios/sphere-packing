import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramMassDet4
noncomputable section
def P0 : Gram.Params := ⟨72,202,1,94,203⟩
def Z0 : List Gram.Root := gramRoot% "MassDet4" 0 72 1 94 203
def P1 : Gram.Params := ⟨29,202,1,90,192⟩
def Z1 : List Gram.Root := gramRoot% "MassDet4" 1 29 1 90 192
def P2 : Gram.Params := ⟨95,202,1,93,202⟩
def Z2 : List Gram.Root := gramRoot% "MassDet4" 2 95 1 93 202
def P3 : Gram.Params := ⟨124,202,1,94,204⟩
def Z3 : List Gram.Root := gramRoot% "MassDet4" 3 124 1 94 204
def P4 : Gram.Params := ⟨87,202,1,90,195⟩
def Z4 : List Gram.Root := gramRoot% "MassDet4" 4 87 1 90 195
end
end D4.Seed.GramMassDet4
