import CountGramRead
set_option maxHeartbeats 1000000000
set_option maxRecDepth 32768
namespace D4.Seed.GramMassOne
noncomputable section
def G0 : List Nat := gramMatrix% "MassOne" 0 195 1
def G1 : List Nat := gramMatrix% "MassOne" 1 103 1
def G2 : List Nat := gramMatrix% "MassOne" 2 292 1
def G3 : List Nat := gramMatrix% "MassOne" 3 395 1
def G4 : List Nat := gramMatrix% "MassOne" 4 312 1
end
end D4.Seed.GramMassOne
