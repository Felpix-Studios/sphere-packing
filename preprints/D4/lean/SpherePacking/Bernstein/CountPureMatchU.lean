import CountPureFaceU
import CountPureBoundU
import CountPurePieceU
import WordSquareSetPureU

namespace D4.Credit.Triple.PureU
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.PureU

def blocks : Pure.Dyadic := ⟨t0,t1,t2,t3,t4⟩

theorem gapEq :
    Q.same 704 (Pure.gap lineTab faceTab blocks 704 503 1000 837 1000000000000000)
      (gapTab.xyz 704) = true := by decide +kernel

#print axioms gapEq

end D4.Credit.Triple.PureU
