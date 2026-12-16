import SpinLiteral

namespace D4.Kernel.SpinLiteral.Match
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pairWords : List Nat := spin_literal% "Match" 0
def mixWords : List Nat := spin_literal% "Match" 1
def selfWords : List Nat := spin_literal% "Match" 2

def pair : Six.Poly := decode 232 pairWords
def mix : Six.Poly := decode 416 mixWords
def self : Six.Poly := decode 608 selfWords
end D4.Kernel.SpinLiteral.Match
