import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIEs2
noncomputable section
def G0 : List Nat := gramMatrix% "IIEs2" 0 72 1
def G1 : List Nat := gramMatrix% "IIEs2" 1 29 1
def G2 : List Nat := gramMatrix% "IIEs2" 2 95 1
def G3 : List Nat := gramMatrix% "IIEs2" 3 124 1
def G4 : List Nat := gramMatrix% "IIEs2" 4 87 1
end
end D4.Seed.GramIIEs2
