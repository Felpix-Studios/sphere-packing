import BernBlock

/-! Truncate a wide Bernstein proposal. The bias is a power of two,
so keeping the high digits rounds the signed difference down. -/
namespace D4.BernBlock

def gather (b w : Nat) : Nat → Nat → Nat
  | 0, q => (q >>> (b-w)) &&& ((1 <<< (w+1))-1)
  | n+1, q =>
    let offset := width b * (1 <<< n)
    let left := gather b w n (q &&& ((1 <<< offset)-1))
    let right := gather b w n (q >>> offset)
    left ||| (right <<< (width w * (1 <<< n)))

def narrow (b w q : Nat) := gather b w 13 q

end D4.BernBlock
