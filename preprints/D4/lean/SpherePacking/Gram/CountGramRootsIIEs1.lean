import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIEs1
noncomputable section
def P0 : Gram.Params := ⟨120,202,1,95,206⟩
def Z0 : List Gram.Root := gramRoot% "IIEs1" 0 120 1 95 206
def P1 : Gram.Params := ⟨57,202,1,86,186⟩
def Z1 : List Gram.Root := gramRoot% "IIEs1" 1 57 1 86 186
def P2 : Gram.Params := ⟨171,202,1,91,199⟩
def Z2 : List Gram.Root := gramRoot% "IIEs1" 2 171 1 91 199
def P3 : Gram.Params := ⟨228,202,1,93,204⟩
def Z3 : List Gram.Root := gramRoot% "IIEs1" 3 228 1 93 204
def P4 : Gram.Params := ⟨171,202,1,86,189⟩
def Z4 : List Gram.Root := gramRoot% "IIEs1" 4 171 1 86 189
end
end D4.Seed.GramIIEs1
