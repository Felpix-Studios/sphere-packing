import CountSeedRead

/-!
## Digit masks on packed words

The low k+1 bits of an unsigned field encode a signed coefficient after
subtracting 2^k. Masking is used only to propose words. The proof uses
the clipped word throughout.
-/
namespace D4.Seed

def mask (w digit : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => digit
  | n+1, d => Nat.rec (motive := fun _ => ℕ) digit (fun i p =>
      Nat.add p (Nat.shiftLeft (mask w digit n (i+1)) (bits w (n+1) i))) d

def top (k : ℕ) := Nat.sub (Nat.shiftLeft 1 (k+1)) 1
def offset (w k n d : ℕ) := mask w (Nat.shiftLeft 1 k) n d

def unpack (w k n d a : ℕ) :=
  ((a &&& mask w (top k) n d : ℕ) : ℤ) - (offset w k n d : ℤ)

def biased (w k n d : ℕ) (z : ℤ) := (Int.add z (Int.ofNat (offset w k n d))).toNat

def clip (w k n d : ℕ) (z : ℤ) := unpack w k n d (biased w k n d z)

def lo (m a : ℕ) := Nat.land a (Nat.sub (Nat.shiftLeft 1 m) 1)
def hi (m a : ℕ) := Nat.shiftRight a m

variable {w k a n d : ℕ}

theorem mask_succ (w j n d : ℕ) :
    mask w j (n+1) (d+1) =
      mask w j (n+1) d + 2^bits w (n+1) d * mask w j n (d+1) := by
  have h : mask w j (n+1) (d+1) =
      mask w j (n+1) d + (mask w j n (d+1) <<< bits w (n+1) d) := by
    simp [mask]
  rw [h, Nat.shiftLeft_eq, Nat.mul_comm]

theorem mask_lt {j : ℕ} (hj : j < 2^w) (n d : ℕ) :
    mask w j n d < 2^bits w n d := by
  induction n generalizing d with
  | zero => simpa [mask,bits,slots] using hj
  | succ n ih =>
    induction d with
    | zero => simpa [mask,bits,slots] using hj
    | succ d hd =>
      rw [mask_succ,bits_succ,pow_add]
      have h := Nat.mul_le_mul_left (2^bits w (n+1) d) (ih (d+1))
      rw [Nat.mul_succ] at h
      omega

theorem lo_eq (m a : ℕ) : lo m a = a % 2^m := by
  change a &&& ((1 <<< m) - 1) = _
  simp [Nat.shiftLeft_eq]
theorem hi_eq (m a : ℕ) : hi m a = a / 2^m := Nat.shiftRight_eq_div_pow _ _

lemma top_eq (k : ℕ) : top k = 2^(k+1)-1 := by
  change (1 <<< (k+1)) - 1 = _
  simp [Nat.shiftLeft_eq]

lemma top_lt (hk : k < w) : top k < 2^w := by
  rw [top_eq]
  have h : 2^(k+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hk
  have := Nat.two_pow_pos (k+1)
  omega

lemma mask_decomp {j : ℕ} (hj : j < 2^w) (n d a : ℕ) :
    a &&& mask w j (n+1) (d+1) =
      (lo (bits w (n+1) d) a &&& mask w j (n+1) d) +
      2^bits w (n+1) d * (hi (bits w (n+1) d) a &&& mask w j n (d+1)) := by
  let b := bits w (n+1) d
  have h : mask w j (n+1) d < 2^b := mask_lt hj _ _
  have hlo : mask w j (n+1) (d+1) % 2^b = mask w j (n+1) d := by
    rw [mask_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have hhi : mask w j (n+1) (d+1) / 2^b = mask w j n (d+1) := by
    rw [mask_succ,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
  have e := Nat.mod_add_div (a &&& mask w j (n+1) (d+1)) (2^b)
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,hlo,hhi] at e
  rw [lo_eq,hi_eq]
  exact e.symm

theorem unpack_succ (hk : k < w) (n d a : ℕ) :
    unpack w k (n+1) (d+1) a =
      join (bits w (n+1) d)
        (unpack w k (n+1) d (lo (bits w (n+1) d) a))
        (unpack w k n (d+1) (hi (bits w (n+1) d) a)) := by
  simp only [unpack,offset,join_eq]
  rw [mask_decomp (top_lt hk),mask_succ w (Nat.shiftLeft 1 k)]
  push_cast
  ring

theorem single_bound (a k : ℕ) :
    (((a &&& top k : ℕ):ℤ) - ↑(Nat.shiftLeft 1 k)).natAbs ≤ 2^k := by
  have h : (a &&& top k) ≤ top k := Nat.and_le_right
  have e : Nat.shiftLeft 1 k = 2^k := by change 1 <<< k = _; simp [Nat.shiftLeft_eq]
  rw [e]
  rw [top_eq,pow_succ] at h ⊢
  omega

theorem unpack_nil (w k d a : ℕ) : (unpack w k 0 d a).natAbs ≤ 2^k := by
  simpa [unpack,offset,mask] using single_bound a k

theorem unpack_zero (w k n a : ℕ) : (unpack w k (n+1) 0 a).natAbs ≤ 2^k := by
  simpa [unpack,offset,mask] using single_bound a k

end D4.Seed
