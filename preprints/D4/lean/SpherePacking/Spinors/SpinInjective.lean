import SpinPack
import CreditCodeSound

/-! Specialize the common integer radix argument to arbitrary variable
widths and arbitrary evaluations of the recovered lower slots. -/
noncomputable section
namespace D4.Spin.Digits
open Finset
abbrev Lanes := List (ℕ × ℤ)

def read {R : Type} [Ring R] (q : Lanes) (f : ℕ → R) : R :=
  (q.map (fun u => (u.2 : R) * f u.1)).sum

def lnorm (q : Lanes) := (q.map (fun u => u.2.natAbs)).sum

def coeff (q : Lanes) (j : ℕ) : ℤ :=
  (q.map (fun u => if u.1 = j then u.2 else 0)).sum

theorem coeff_bound (q : Lanes) (j : ℕ) : (coeff q j).natAbs ≤ lnorm q := by
  induction q with
  | nil => simp [coeff,lnorm]
  | cons u q ih =>
    simp only [coeff,lnorm,List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (by split <;> simp) ih)

theorem read_eq {R : Type} [Ring R] (q : Lanes) (f : ℕ → R) {m : ℕ}
    (h : ∀ u ∈ q, u.1 < m) :
    read q f = ∑ j ∈ range m, (coeff q j : R) * f j := by
  induction q with
  | nil => simp [coeff,read]
  | cons u q ih =>
    have hu := h u (by simp)
    specialize ih (fun v hv => h v (by simp [hv]))
    have step (j : ℕ) : coeff (u::q) j = (if u.1 = j then u.2 else 0) + coeff q j :=
      by simp [coeff]
    simp only [step,Int.cast_add,add_mul,sum_add_distrib,← ih]
    simp [read,ite_mul,hu]

theorem transfer {q r : Lanes} {w m : ℕ} (f : ℕ → ℝ)
    (hq : ∀ u ∈ q, u.1 < m) (hr : ∀ u ∈ r, u.1 < m)
    (small : lnorm q + lnorm r < 2^w)
    (eq : read q (fun j => ((2:ℤ)^w)^j) = read r (fun j => ((2:ℤ)^w)^j)) :
    read q f = read r f := by
  rw [read_eq _ _ hq,read_eq _ _ hr] at eq ⊢
  simp only [Int.cast_id] at eq
  have h : ∀ i < m, (coeff q i - coeff r i).natAbs < ((2:ℤ)^w).natAbs := by
    intro i _
    refine (Int.natAbs_sub_le _ _).trans_lt ?_
    refine (Nat.add_le_add (coeff_bound q i) (coeff_bound r i)).trans_lt ?_
    simpa [Int.natAbs_pow] using small
  have key := D4.Credit.Triple.radix_unique ((2:ℤ)^w) (by positivity) m
    (fun i => coeff q i - coeff r i) h
    (by simp only [sub_mul,sum_sub_distrib,eq,sub_self])
  exact sum_congr rfl fun j hj => by rw [sub_eq_zero.mp (key j (mem_range.mp hj))]

#print axioms transfer
end D4.Spin.Digits
