import SpinUnordered
import CountEndpoint

/-! Physical contractions for all singleton, pair and augmented labels.
    Repeated labels are kept inside the same table on the diagonal. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ}

theorem Physical.Realized.swap (h : Physical.Realized S t) (i j : ι) : t i j = t j i := by
  obtain ⟨u,_,rfl⟩ := h
  exact real_inner_comm _ _

theorem Physical.Realized.diagonal (h : Physical.Realized S t) {i : ι} (hi : i ∈ S) :
    t i i = 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  simp [hu i hi]

namespace Kernel
variable [DecidableEq ι] [Nonempty ι] {P : Spin.Table} {L : Bank} {i j k l e f : ι}

def self (L : Bank) (P : Spin.Table) (x : ℝ) :=
  value L P true true 1 1 x x x x

def cross (L : Bank) (P : Spin.Table) (u x y : ℝ) :=
  2 * value L P false true u 1 x x y y

def diag (L : Bank) (P : Spin.Table) (u : ℝ) :=
  value L P false false u u 1 u u 1

def common (L : Bank) (P : Spin.Table) (u v x : ℝ) :=
  2 * value L P false false u v 1 v u x

theorem pairs (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized S t)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (d : i ≠ j) (r : k ≠ l) :
    canonical L P t {i,j} {k,l} = onSites L P t false false i j k l := by
  rw [canonical_at h pass phys hi hj hk hl,decide_eq_false d,decide_eq_false r]

theorem diagonal (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized S t) (hi : i ∈ S) (hj : j ∈ S) (d : i ≠ j) :
    canonical L P t {i,j} {i,j} = diag L P (t i j) := by
  rw [pairs h pass phys hi hj hi hj d d,onSites,phys.diagonal hi,phys.diagonal hj,
    phys.swap j i]; rfl

theorem commonEq (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized S t) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (d : i ≠ j) (r : i ≠ k) :
    canonical L P t {i,j} {i,k} + canonical L P t {i,k} {i,j} =
    common L P (t i j) (t i k) (t j k) := by
  rw [pairs h pass phys hi hj hi hk d r,pairs h pass phys hi hk hi hj r d,
    onSites_symm h pass phys false false hi hk hi hj,← two_mul,
    onSites,phys.diagonal hi,phys.swap j i]; rfl

theorem sites (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized S t) (he : e ∈ S) (hf : f ∈ S) :
    canonical L P t {e} {f} = self L P (t e f) := by
  have k := canonical_at h pass phys he he hf hf
  simpa [onSites,phys.diagonal he,phys.diagonal hf,self] using k

theorem twoOrders (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized S t) (hi : i ∈ S) (hj : j ∈ S)
    (he : e ∈ S) (d : i ≠ j) :
    canonical L P t {i,j} {e} + canonical L P t {e} {i,j} =
    cross L P (t i j) (t i e) (t j e) := by
  have a := canonical_at h pass phys hi hj he he
  have b := canonical_at h pass phys he he hi hj
  simp [d] at a b
  rw [a,b,onSites_symm h pass phys true false he he hi hj,← two_mul,onSites,phys.diagonal he]
  rfl

#print axioms diagonal
#print axioms commonEq
#print axioms sites
#print axioms twoOrders
end Kernel
end D4
