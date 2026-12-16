import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIEs2
noncomputable section
def P0 : Gram.Params := ⟨72,202,1,89,193⟩
def Z0 : List Gram.Root := gramRoot% "IIEs2" 0 72 1 89 193
def P1 : Gram.Params := ⟨29,202,1,84,180⟩
def Z1 : List Gram.Root := gramRoot% "IIEs2" 1 29 1 84 180
def P2 : Gram.Params := ⟨95,202,1,86,188⟩
def Z2 : List Gram.Root := gramRoot% "IIEs2" 2 95 1 86 188
def P3 : Gram.Params := ⟨124,202,1,86,188⟩
def Z3 : List Gram.Root := gramRoot% "IIEs2" 3 124 1 86 188
def P4 : Gram.Params := ⟨87,202,1,85,185⟩
def Z4 : List Gram.Root := gramRoot% "IIEs2" 4 87 1 85 185
end
end D4.Seed.GramIIEs2
