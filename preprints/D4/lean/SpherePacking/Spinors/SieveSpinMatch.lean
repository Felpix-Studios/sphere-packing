import SieveSpinSound
import SieveSpinStage
import SpinLiteralMatch

namespace D4.Kernel.SpinLiteral.Match
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 512

def word : Int := sieveSpinWord% pairWords 1134

theorem converted : Dense.verify 11 pairWords word = true := by decide +kernel

theorem packed (x y z u v r : ℝ) :
    Seed.Rep 256 [x,y,z,u,v,r] 16 (2^240) word (Six.eval x y z u v r pair) :=
  Dense.sound x y z u v r converted

#print axioms converted
#print axioms packed
end D4.Kernel.SpinLiteral.Match
