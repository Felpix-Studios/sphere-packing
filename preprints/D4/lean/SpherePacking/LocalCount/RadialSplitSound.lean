import RadialSplit
import BernWide

namespace D4.Radial.Cube
open BernBlock

variable {w q n b : ℕ} {x y z : ℝ}

lemma first (a : Bool) (q w : ℕ)
    (lx : 0 ≤ x) (hx : x ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1)
    (lz : 0 ≤ z) (hz : z ≤ 1) :
    total w (half w 1 q a) .x x y z ≤ total w q .x (parent a x) y z := by
  rw [cycle_total w (half w 1 q a) .x]
  exact split_total .x w q a lx hx ly hy lz hz

theorem pass_sound (ok : pass w n q = true)
    (lx : 0 ≤ x) (hx : x ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1)
    (lz : 0 ≤ z) (hz : z ≤ 1) : 0 ≤ total w q .x x y z := by
  induction n generalizing q x with
  | zero => exact good_total ok lx hx ly hy lz hz
  | succ n ih =>
    rw [pass,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with good|⟨l,r⟩
    · exact good_total good lx hx ly hy lz hz
    rcases le_total x (1/2) with lo | hi
    · have a : 0 ≤ 2*x := by linarith
      have b : 2*x ≤ 1 := by linarith
      have h := (ih l a b).trans (first false q w a b ly hy lz hz)
      rwa [show parent false (2*x) = x by simp [parent]] at h
    · have a : 0 ≤ 2*x-1 := by linarith
      have b : 2*x-1 ≤ 1 := by linarith
      have h := (ih r a b).trans (first true q w a b ly hy lz hz)
      rwa [show parent true (2*x-1) = x by simp [parent]] at h

theorem checked_sound (hb : 62 ≤ b) (ok : checked b q = true)
    (lx : 0 ≤ x) (hx : x ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1)
    (lz : 0 ≤ z) (hz : z ≤ 1) : 0 ≤ total b q .x x y z := by
  have h := pass_sound (w:=62) (n:=6) (q:=narrow b 62 q) ok lx hx ly hy lz hz
  exact (mul_nonneg (by positivity) h).trans (wide_lower hb q .x lx hx ly hy lz hz)

#print axioms checked_sound
end D4.Radial.Cube
