import CountSpin

/-! Exact packed signs with a small literal footprint. Each literal stores
    16 unsigned magnitudes with signs encoded by the low bit. All checks
    run on the decoded matrices themselves. -/
namespace D4
namespace Packed

structure Data where
  width : ℕ
  size : ℕ
  words : Array ℕ

def signed (x : ℕ) : ℤ :=
  if x%2 = 1 then -((x/2 : ℕ):ℤ) else ((x/2 : ℕ):ℤ)

def decode (a : Data) (i : ℕ) : ℤ :=
  signed (((a.words[i/16]?.getD 0) >>> (a.width*(i%16))) % (1 <<< a.width))

def values (a : Data) : Array ℤ :=
  ((List.range a.size).map (decode a)).toArray

def canonical (a : Data) : Bool :=
  decide (0 < a.width) && decide (a.width ≤ 480) && decide (a.words.size = (a.size+15)/16) &&
    (List.range a.words.size).all (fun i =>
      decide ((a.words[i]?.getD 0) < 1 <<< (a.width*min 16 (a.size-i*16))))

structure Matrix where
  n : ℕ
  c : ℕ
  g : Data
  z : Data

def Matrix.ok (M : Matrix) : Bool :=
  canonical M.g && canonical M.z && Table.ok M.n M.c (values M.g) (values M.z)

theorem Matrix.psd {M : Matrix} (h : M.ok = true) :
    Zonal.PSD (Finset.range M.n) (Table.value Block.den (values M.g)) := by
  simp only [ok,Bool.and_eq_true] at h
  exact Table.check h.2 (by norm_num [Block.den])

structure Spin where
  m : ℕ
  s : ℕ
  count : ℕ
  extra : Bool
  amp : ℕ
  mat : Matrix

noncomputable def Spin.part (r : Spin) : Kernel.Part :=
  ⟨r.m,r.s,r.mat.n,r.count,r.extra,r.amp / Block.den,values r.mat.g⟩

#print axioms Matrix.psd
end Packed
end D4
