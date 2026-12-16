import CountQ

/-! Dense trivariate coefficient data in increasing z, y, x order.
The words are proposals. A separate kernel comparison proves the
complete polynomial identity with the sum of squares. -/
namespace D4.Credit.Triple.Squares

def shift (w : Nat) (D : Degree) (p : Code) : Code :=
  let b := Nat.mul w D.key
  ⟨Nat.shiftLeft p.plus b,Nat.shiftLeft p.minus b,p.size,D.add p.deg⟩

def scalar (a q : Nat) : Code :=
  let v := Nat.mod q (Nat.shiftLeft 1 (Nat.succ a))
  let o := Nat.shiftLeft 1 a
  ⟨v,o,Nat.add v o,⟨0,0,0⟩⟩

def row (w a : Nat) (D : Degree) : Nat → Nat → Code
  | 0, q => scalar a q
  | n+1, q => (scalar a q).plusCode
      (shift w D (row w a D n (Nat.shiftRight q (Nat.succ a))))

def plane (w a : Nat) (D E : Degree) : Nat → Nat → Code
  | 0, q => scalar a q
  | n+1, q => (row w a D (n+1) q).plusCode
      (shift w E (plane w a D E n (Nat.shiftRight q (Nat.mul (Nat.succ a) (Nat.add n 2)))))

def skip (a n : Nat) : Nat :=
  Nat.mul (Nat.succ a) (Nat.div (Nat.mul (Nat.add n 2) (Nat.add n 3)) 2)

def atDegrees (w a : Nat) (D E F : Degree) : Nat → Nat → Code
  | 0, q => scalar a q
  | n+1, q => (plane w a D E (n+1) q).plusCode
      (shift w F (atDegrees w a D E F n (Nat.shiftRight q (skip a n))))

def dense (w a : Nat) :=
  atDegrees w a ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩

structure Packed where
  degree : Nat
  bits : Nat
  word : Nat

def Packed.read (p : Packed) (w : Nat) (D E F : Degree) : Q :=
  ⟨atDegrees w p.bits D E F p.degree p.word, Nat.shiftLeft 1 168⟩

def Packed.readXYZ (p : Packed) (w : Nat) : Q :=
  p.read w ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩

def series (w a d : Nat) : List Nat → Code
  | [] => Code.zero
  | q :: qs =>
    let p := dense w a d q
    (p.times p).plusCode (series w a d qs)

def test (w a b d : Nat) (qs : List Nat) (r : Nat) : Bool :=
  Code.same w (series w a d qs) (dense w b (Nat.mul 2 d) r)

end D4.Credit.Triple.Squares
