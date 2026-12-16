import SpinCheck

/-!
# Packed exact spinor table format

Each record contains an exponent code in base 16 and a signed integer
numerator. The power order is a,b,c,d, with a the most significant
digit. A malformed row cannot pass the inventory test.
-/

namespace D4.Spin.Sparse

def address (l m i j : ℕ) : ℕ := ((l*16+m)*16+i)*16+j

def decodeExp (n : ℕ) : Exp :=
  ⟨n/4096,(n/256)%16,(n/16)%16,n%16,0⟩

end D4.Spin.Sparse
