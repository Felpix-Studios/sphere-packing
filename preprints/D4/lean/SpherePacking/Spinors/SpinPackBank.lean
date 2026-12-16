import SpinPackLists

/-!
# The radial bank calculation

A row of the coefficient table is selected by its two column labels.
For a fixed pair of labels, the ordinary powers of u,v and the optional
singleton amplitude are combined in one signed integer.
-/

namespace D4.Kernel.Pack
open Spin.Sparse

def labels (r : Packed.Spin) (p : Bool) :=
  if p then r.extra.toNat else r.count

def levels (r : Packed.Spin) (p : Bool) := if p then 1 else order r

def loc (r : Packed.Spin) (p : Bool) (i a : ℕ) :=
  if p then r.mat.n - 1 else a*r.count+i

def amp (r : Packed.Spin) (p : Bool) := if p then r.amp else 1

def digit (r : Packed.Spin) (i j : ℕ) : ℤ :=
  let g := r.mat.g
  let n := Table.idx (max i j) (min i j)
  if Nat.blt n g.size then Packed.decode g n else 0

def field (r : Packed.Spin) (p q : Bool) (i j a b : ℕ) : ℤ :=
  digit r (loc r p i a) (loc r q j b) * (amp r p:ℤ) * (amp r q:ℤ)

def group (w : ℕ) (r : Packed.Spin) (p q : Bool) (i j : ℕ) : ℤ :=
  sumInt (fun a => sumInt (fun b =>
    code w a b (field r p q i j a b)) (levels r q)) (levels r p)

def piece (w : ℕ) (r : Packed.Spin) (p q : Bool) (i j : ℕ) : Grid :=
  let k := colIndex r i
  let t := colIndex r j
  let z := group w r p q i j
  if Nat.ble j i then pull w (r.s+r.m) r.m k t false z
  else pull w (r.s+r.m) r.m t k true z

def chunk (w : ℕ) (p q : Bool) (r : Packed.Spin) : Grid :=
  parts (fun i => parts (piece w r p q i) (List.range (labels r q))) (List.range (labels r p))

def fits (a b l m i j : ℕ) (flip : Bool) (u : Item) : Bool :=
  let e := u.1
  let h := ht l m i j e
  let h := if flip then trans h else h
  Nat.ble (e.a+e.b+e.c+e.d) 14 && Nat.ble u.2.natAbs (2^54) &&
    Nat.ble (a+h.p+h.q) 8 && Nat.ble (b+h.r+h.t) 8 &&
    Nat.ble (h.p+h.q+h.r+h.t) 14

def sourceFits (a b l m i j : ℕ) (flip : Bool) :=
  let row := raw14 l m i j
  Nat.ble row.length 140 && row.all (fits a b l m i j flip)

def pieceFits (r : Packed.Spin) (p q : Bool) (i j : ℕ) :=
  let k := colIndex r i
  let t := colIndex r j
  let ok := sourceFits (levels r p - 1) (levels r q - 1) (r.s+r.m) r.m
  if Nat.ble j i then ok k t false else ok t k true

def regular (r : Packed.Spin) : Bool :=
  decide (0 < r.count ∧ r.count ≤ 8 ∧ order r ≤ 9 ∧
    r.mat.n = order r*r.count+r.extra.toNat ∧
    r.mat.g.width ≤ 200 ∧ r.amp ≤ 2^192 ∧ (r.extra = true → r.m = 0) ∧
    r.m%2 + 2*(r.count-1) ≤ r.s)

def bounded (p q : Bool) (r : Packed.Spin) :=
  regular r && (List.range (labels r p)).all fun i =>
    (List.range (labels r q)).all fun j => pieceFits r p q i j

def extraBudget (p : Bool) : ℕ := (2^192)^p.toNat
def fee (p q : Bool) : ℕ := 2^200 * extraBudget p * extraBudget q
def groupCost (p q : Bool) := 9 * (9 * fee p q)
def itemCost (p q : Bool) := 2^54 * groupCost p q * 4^14
def pieceCost (p q : Bool) := 140 * itemCost p q
def blockCost (p q : Bool) := 8 * (8 * pieceCost p q)
def width (p q : Bool) := 384 + 192 * (p.toNat+q.toNat)

end D4.Kernel.Pack
