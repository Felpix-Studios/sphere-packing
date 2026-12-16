import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIOne
noncomputable section
def P0 : Gram.Params := ⟨195,202,1,98,214⟩
def Z0 : List Gram.Root := gramRoot% "IIOne" 0 195 1 98 214
def P1 : Gram.Params := ⟨103,202,1,91,198⟩
def Z1 : List Gram.Root := gramRoot% "IIOne" 1 103 1 91 198
def P2 : Gram.Params := ⟨292,202,1,96,211⟩
def Z2 : List Gram.Root := gramRoot% "IIOne" 2 292 1 96 211
def P3 : Gram.Params := ⟨395,202,1,95,210⟩
def Z3 : List Gram.Root := gramRoot% "IIOne" 3 395 1 95 210
def P4 : Gram.Params := ⟨312,202,1,94,207⟩
def Z4 : List Gram.Root := gramRoot% "IIOne" 4 312 1 94 207
end
end D4.Seed.GramIIOne
