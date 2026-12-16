import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIDet4
noncomputable section
def P0 : Gram.Params := ⟨72,202,1,93,201⟩
def Z0 : List Gram.Root := gramRoot% "IIDet4" 0 72 1 93 201
def P1 : Gram.Params := ⟨29,202,1,87,186⟩
def Z1 : List Gram.Root := gramRoot% "IIDet4" 1 29 1 87 186
def P2 : Gram.Params := ⟨95,202,1,89,194⟩
def Z2 : List Gram.Root := gramRoot% "IIDet4" 2 95 1 89 194
def P3 : Gram.Params := ⟨124,202,1,89,194⟩
def Z3 : List Gram.Root := gramRoot% "IIDet4" 3 124 1 89 194
def P4 : Gram.Params := ⟨87,202,1,87,189⟩
def Z4 : List Gram.Root := gramRoot% "IIDet4" 4 87 1 87 189
end
end D4.Seed.GramIIDet4
