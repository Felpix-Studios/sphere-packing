import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramIIDet4
noncomputable section
def G0 : List Nat := gramMatrix% "IIDet4" 0 72 1
def G1 : List Nat := gramMatrix% "IIDet4" 1 29 1
def G2 : List Nat := gramMatrix% "IIDet4" 2 95 1
def G3 : List Nat := gramMatrix% "IIDet4" 3 124 1
def G4 : List Nat := gramMatrix% "IIDet4" 4 87 1
end
end D4.Seed.GramIIDet4
