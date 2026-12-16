import SpinLiteral

namespace D4.Kernel.SpinLiteral.Mass
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pairWords : List Nat := spin_literal% "Mass" 0
def pair : Six.Poly := decode 232 pairWords
end D4.Kernel.SpinLiteral.Mass
