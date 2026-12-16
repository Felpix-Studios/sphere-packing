import CountSeedRow
import CountSeedPositive

namespace D4.Seed

theorem walk_add (k a : ℕ) (v : List ℤ) :
    walk (k+1) a v = walk k a v + scalar (a >>> (203*k)) * atI v k := by
  induction k generalizing a v with
  | zero =>
    cases v <;> simp [walk,atI]
  | succ k ih =>
    change scalar a * v.headD 0 + walk (k+1) (a >>> 203) v.tail =
      (scalar a * v.headD 0 + walk k (a >>> 203) v.tail) +
      scalar (a >>> (203*(k+1))) * atI v (k+1)
    rw [ih,add_assoc,← Nat.shiftRight_add,show 203 + 203*k = 203*(k+1) by omega]
    have e : atI v.tail k = atI v (k+1) := by cases v <;> simp [atI]
    rw [e]

theorem walk_eq (g : List ℕ) (i : ℕ) (v : List ℤ) (k : ℕ) :
    walk k (g[i]?.getD 0) v = rdot 202 g i v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_add,ih,rdot]
    have e (x : ℕ) : scalar x = (x % (1 <<< 203) : ℕ) - (↑(1 <<< 202:ℕ):ℤ) := by
      change ((x &&& ((1 <<< 203)-1) : ℕ):ℤ) - _ = _
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
      rfl
    rw [e]
    rfl

theorem walkOK_eq (g : List ℕ) (n : ℕ) (v r : List ℤ) :
    walkOK g n v r = rowOK g n v r := by
  funext i
  simp [walkOK,rowOK,walk_eq]

#print axioms walkOK_eq
end D4.Seed
