import SieveSpinSound

/-! Divide the arithmetic tests into independently checked ranges of
source records. Concatenation preserves the original order of terms. -/
namespace D4.Kernel.SpinLiteral.Dense
open Seed

def Encodes (ts : List Nat) (z : Int) (bound : Nat) : Prop :=
  ∀ (x y a b c d : ℝ),
    Rep 256 [x,y,a,b,c,d] 16 bound z (Six.eval x y a b c d (decode 232 ts))

variable {ts : List ℕ} {n : ℕ} {p : Piece} {k m : ℕ} {u v w : ℤ}

theorem piece (h : valid n ts p = true) : Encodes ts p.value p.mass := by
  intro x y a b c d
  obtain ⟨t,e,g⟩ := tree_sound x y a b c d n ts
  simp only [valid,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,List.isEmpty_iff] at h
  rw [h.1.1.1] at e
  rw [show decode 232 [] = [] by rfl, List.append_nil] at e
  rw [← h.2,e]
  exact (g (h.1.1.2.trans h.1.2)).weaken h.1.1.2

theorem cut (n : ℕ) (a : Encodes (ts.take n) u k) (b : Encodes (ts.drop n) v m) :
    Encodes ts (u+v) (k+m) := by
  intro x y i j l r
  have app (p q : List ℕ) :
      Six.eval x y i j l r (decode 232 (p++q)) =
        Six.eval x y i j l r (decode 232 p) + Six.eval x y i j l r (decode 232 q) := by
    simp [decode,Six.eval,Six.apply]
  rw [← List.take_append_drop n ts,app]
  exact (a x y i j l r).add (b x y i j l r)

theorem finish (a : Encodes ts u k) (eq : u = w) (le : k ≤ 2^240) : Encodes ts w (2^240) := by
  intro x y i j l r
  rw [← eq]
  exact (a x y i j l r).weaken le

#print axioms piece
#print axioms cut
#print axioms finish
end D4.Kernel.SpinLiteral.Dense
