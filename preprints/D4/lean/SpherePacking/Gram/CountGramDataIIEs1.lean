import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIEs1
noncomputable section
def G0 : List Nat := gramMatrix% "IIEs1" 0 120 1
def G1 : List Nat := gramMatrix% "IIEs1" 1 57 1
def G2 : List Nat := gramMatrix% "IIEs1" 2 171 1
def G3 : List Nat := gramMatrix% "IIEs1" 3 228 1
def G4 : List Nat := gramMatrix% "IIEs1" 4 171 1
end
end D4.Seed.GramIIEs1
