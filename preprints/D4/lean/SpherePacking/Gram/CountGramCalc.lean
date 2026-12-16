import Init

/-! Kernel evaluation of packed Gram tables. Inputs include both digit
    orientations of each proposed factor row, together with the sum.
    All fields are checked. -/
namespace D4.Gram

structure Params where
  n : Nat
  w : Nat
  c : Nat
  t : Nat
  q : Nat

structure Root where
  f : Nat
  r : Nat
  s : Nat

def Params.base (p : Params) := Nat.shiftLeft 1 p.q
def Params.bias (p : Params) := Nat.shiftLeft 1 p.t
def Params.cap (p : Params) := Nat.mul 2 p.bias
def Params.size (p : Params) (G : List Nat) (Z : List Root) : Bool :=
  Nat.beq G.length p.n && Nat.beq Z.length p.n &&
  Nat.blt 0 p.n && Nat.blt 0 p.c &&
  Nat.blt (p.n * p.n * (p.cap*p.cap)) p.base

def digits (p : Params) : Nat → Nat → Nat → Nat → Bool
  | 0, x, y, s => Nat.beq x 0 && Nat.beq y 0 && Nat.beq s 0
  | n+1, x, y, s =>
    let i := Nat.mul p.q n
    let a := Nat.shiftRight x i
    Nat.blt a p.cap && Nat.beq a (Nat.mod y p.base) && Nat.ble a s &&
      digits p n (Nat.sub x (Nat.shiftLeft a i)) (Nat.shiftRight y p.q) (Nat.sub s a)

def read (w g j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight g (Nat.mul (Nat.succ w) j)) (Nat.shiftLeft 1 (Nat.succ w))

def middle (p : Params) (a b : Root) :=
  Nat.mod (Nat.shiftRight (Nat.mul a.f b.r) (Nat.mul p.q (Nat.sub p.n 1))) p.base

def pos (p : Params) (g : Nat) (a b : Root) (j : Nat) :=
  Nat.add (Nat.mul p.c (read p.w g j)) (Nat.mul p.bias (Nat.add a.s b.s))
def neg (p : Params) (a b : Root) :=
  Nat.add (Nat.add (Nat.mul p.c (Nat.shiftLeft 1 p.w)) (Nat.mul p.n (Nat.mul p.bias p.bias)))
    (middle p a b)

def absDiff (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)
def cost (p : Params) (g : Nat) (a : Root) : Nat → List Root → Nat
  | _, [] => 0
  | j, b :: bs => Nat.add (absDiff (pos p g a b j) (neg p a b)) (cost p g a (Nat.add j 1) bs)

def sym (w i g : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, b :: bs => Nat.beq (read w g j) (read w b i) && sym w i g (Nat.add j 1) bs

def getZ (Z : List Root) (i : Nat) : Root := Z[i]?.getD ⟨0,0,0⟩
def getG (G : List Nat) (i : Nat) : Nat := G[i]?.getD 0

def row (p : Params) (G : List Nat) (Z : List Root) (i : Nat) :=
  let g := getG G i
  let a := getZ Z i
  digits p p.n a.f a.r a.s && sym p.w i g 0 G &&
  Nat.ble (Nat.add (cost p g a 0 Z) (Nat.mul 2 (neg p a a))) (Nat.mul 2 (pos p g a a i))

def block (p : Params) (G : List Nat) (Z : List Root) : Nat → Nat → Bool
  | _, 0 => true
  | i, k+1 => row p G Z i && block p G Z (Nat.add i 1) k

end D4.Gram
