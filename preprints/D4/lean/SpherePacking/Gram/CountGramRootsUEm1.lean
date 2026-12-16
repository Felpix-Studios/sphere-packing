import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramUEm1
noncomputable section
def P0 : Gram.Params := ⟨72,202,1,90,195⟩
def Z0 : List Gram.Root := gramRoot% "UEm1" 0 72 1 90 195
def P1 : Gram.Params := ⟨29,202,1,86,184⟩
def Z1 : List Gram.Root := gramRoot% "UEm1" 1 29 1 86 184
def P2 : Gram.Params := ⟨95,202,1,88,192⟩
def Z2 : List Gram.Root := gramRoot% "UEm1" 2 95 1 88 192
def P3 : Gram.Params := ⟨124,202,1,89,194⟩
def Z3 : List Gram.Root := gramRoot% "UEm1" 3 124 1 89 194
def P4 : Gram.Params := ⟨87,202,1,87,189⟩
def Z4 : List Gram.Root := gramRoot% "UEm1" 4 87 1 87 189
end
end D4.Seed.GramUEm1
