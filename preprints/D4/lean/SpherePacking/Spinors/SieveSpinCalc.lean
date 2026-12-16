import CountSeedPlan

/-! Shift relative to a common exponent position. This keeps intermediate
words short even when the monomials are near the high end of the table.
No ordering or sign condition on the input is required. -/
namespace D4.Kernel.SpinLiteral.Dense
open Seed

structure Block where
  off : Nat
  pos : Nat
  neg : Nat
  mass : Nat

def Block.value (a : Block) : Int :=
  Int.sub (Int.ofNat (Nat.shiftLeft a.pos a.off)) (Int.ofNat (Nat.shiftLeft a.neg a.off))

def zero : Block := ⟨19100928,0,0,0⟩

def combine (a b : Block) : Block :=
  let k := Nat.min a.off b.off
  let i := Nat.sub a.off k
  let j := Nat.sub b.off k
  ⟨k,Nat.add (Nat.shiftLeft a.pos i) (Nat.shiftLeft b.pos j),
     Nat.add (Nat.shiftLeft a.neg i) (Nat.shiftLeft b.neg j),Nat.add a.mass b.mass⟩

def cutoff := Nat.shiftLeft 1 240
def bias := Nat.shiftLeft 1 231

def rankStep (n d : Nat) := if Nat.beq d 0 then 0 else slots n (d-1)

def place (i j k l m n : Nat) :=
  let a := Nat.sub 16 i
  let b := Nat.sub a j
  let c := Nat.sub b k
  let d := Nat.sub c l
  let e := Nat.sub d m
  let f := Nat.sub e n
  Nat.mul 256 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (rankStep 1 f))
    (rankStep 2 e)) (rankStep 3 d)) (rankStep 4 c)) (rankStep 5 b)) (rankStep 6 a))

def atKey (i j k l m n v : Nat) : Block :=
  let degree := Nat.add i (Nat.add j (Nat.add k (Nat.add l (Nat.add m n))))
  let cost := bif Nat.ble degree 16 then Nat.add (v-bias) (bias-v) else Nat.succ cutoff
  ⟨place i j k l m n, v, bias, cost⟩

def atom (t : Nat) : Block :=
  let n := Nat.mod t 1073741824
  let v := Nat.mod (Nat.shiftRight t 30) (Nat.shiftLeft 1 232)
  atKey (n/33554432) (n/1048576%32) (n/32768%32) (n/1024%32) (n/32%32) (n%32) v

def chunk : Nat → Nat → Block
  | 0, _ => zero
  | n+1, t => if Nat.beq t 0 then zero else
    combine (atom t) (chunk n (Nat.shiftRight t 262))

def tree : Nat → List Nat → Block × List Nat
  | 0, [] => (zero,[])
  | 0, t::ts => (chunk 32 t,ts)
  | n+1, ts =>
    let a := tree n ts
    let b := tree n a.2
    (combine a.1 b.1,b.2)

def verify (depth : Nat) (ts : List Nat) (word : Int) :=
  let b := tree depth ts
  b.2.isEmpty && Nat.ble b.1.mass cutoff && decide (b.1.value = word)

end D4.Kernel.SpinLiteral.Dense

namespace D4.Kernel.SpinLiteral.Dense

structure Piece where
  off : Nat
  signed : Int
  mass : Nat

def Piece.value (a : Piece) : Int := Int.shiftLeft a.signed a.off

def valid (depth : Nat) (ts : List Nat) (a : Piece) :=
  let b := tree depth ts
  b.2.isEmpty && Nat.ble b.1.mass a.mass && Nat.ble a.mass cutoff &&
    decide (b.1.value = a.value)

end D4.Kernel.SpinLiteral.Dense
