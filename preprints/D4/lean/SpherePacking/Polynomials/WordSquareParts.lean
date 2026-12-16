import WordSquareCalc
namespace D4.Credit.Triple.Squares

def sumPacked (w : Nat) : List Packed → Q
  | [] => 0
  | p::ps => p.readXYZ w + sumPacked w ps

def compare (w : Nat) (ps : List Packed) (p : Packed) :=
  Q.same w (sumPacked w ps) (p.readXYZ w)

def permute (w : Nat) (p : Packed) : Q :=
  p.readXYZ w + p.read w ⟨1,0,0⟩ ⟨0,0,1⟩ ⟨0,1,0⟩ +
  p.read w ⟨0,1,0⟩ ⟨1,0,0⟩ ⟨0,0,1⟩ + p.read w ⟨0,1,0⟩ ⟨0,0,1⟩ ⟨1,0,0⟩ +
  p.read w ⟨0,0,1⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ + p.read w ⟨0,0,1⟩ ⟨0,1,0⟩ ⟨1,0,0⟩

def sixfold (w : Nat) (p r : Packed) := Q.same w (permute w p) (r.readXYZ w)

end D4.Credit.Triple.Squares
