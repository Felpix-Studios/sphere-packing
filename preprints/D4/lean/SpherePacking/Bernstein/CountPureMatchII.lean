import CountPureFaceII
import CountPureBoundII
import CountPurePieceII
import WordSquareSetPureII

namespace D4.Credit.Triple.PureII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

open Squares.PureII

def blocks : Pure.Dyadic := ⟨t0,t1,t2,t3,t4⟩

theorem gapEq :
    Q.same 704 (Pure.gap lineTab faceTab blocks 704 257423 500000 35952933 20000000000000)
      (gapTab.xyz 704) = true := by decide +kernel

#print axioms gapEq

end D4.Credit.Triple.PureII
