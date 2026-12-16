import CountSeedLinear

/-! Evaluate a Gram form with implicit integer vectors. This avoids
materializing intermediate words in the proof environment. -/
namespace D4.Seed.Direct

def dot (w d : Nat) (g : List Nat) (p : Plan) (i : Nat) : Nat → Int
  | 0 => 0
  | j+1 =>
    Int.add (dot w d g p i j)
      (Int.mul (atG 202 g i j) (p.column w d j d [0,0,0,0,0,0]))

def row (w d n : Nat) (g : List Nat) (p : Plan) (i : Nat) : Int :=
  if Nat.blt i n then dot w d g p i n else 0

def value (w d n : Nat) (g : List Nat) (p : Plan) :=
  p.output w 6 d d (row w d n g p)

end D4.Seed.Direct
