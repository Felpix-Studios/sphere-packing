import CountSeedFixed
import CountSeedPositive
import CountSeedBias

namespace D4.Seed
open Finset
namespace Plan
variable {w d : ℕ} {xs : List ℝ}

variable {r : ℕ → ℤ} {f : ℕ → ℝ} {n s b t : ℕ}

theorem fixed_contract {c : ℕ} (p : Plan) (hw : 0 < w) (hf : Fits w c) (hc : p.mass*b ≤ c)
    (h : ∀ i, Rep w xs s b (r i) (f i))
    (zero : ∀ i, n ≤ i → f i = 0) :
    Rep w xs (s+t) (p.mass*b) (p.fixed w xs.length s c t r)
      (∑ i ∈ range n, p.coord xs i t * f i) := by
  induction p generalizing r f t with
  | term j c =>
    cases t with
    | zero =>
      simp only [fixed,coord,Nat.beq_eq,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range]
      have hj : (if j < n then (c:ℝ) * f j else 0) = (c:ℝ) * f j := by
        split
        · rfl
        · rename_i he
          rw [zero j (by omega), mul_zero]
      rw [hj]
      exact (h j).scale c
    | succ t =>
      simp only [fixed,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  | add p q ph qh =>
    change (p.mass+q.mass)*b ≤ c at hc
    rw [add_mul] at hc
    have hl : p.mass*b ≤ c := by omega
    have hr : q.mass*b ≤ c := by omega
    rw [show (Plan.add p q).mass = p.mass + q.mass from rfl,add_mul]
    simp only [fixed,coord,add_mul,sum_add_distrib]
    exact (ph (t:=t) hl h zero).add (qh (t:=t) hr h zero)
  | mul j p ih =>
    cases t with
    | zero =>
      simp only [fixed,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    | succ t =>
      simp only [fixed,coord,mul_assoc,← mul_sum]
      change p.mass*b ≤ c at hc
      have a := ih (t:=t) hc h zero
      split
      · rename_i hj
        rw [Nat.beq_eq] at hj
        subst j
        have e : Seed.bump w xs.length 0 (s+t) (p.fixed w xs.length s c t r) =
            p.fixed w xs.length s c t r := by cases xs <;> simp [Seed.bump]
        have u := a.bump hw (by unfold Fits at *; omega) 0
        rw [e] at u
        exact u
      · exact Unsigned.timesVar_tight a hc hf j
  | keep m p ih =>
    let g := fun i => if m.testBit i then f i else 0
    have hg (i : ℕ) : Rep w xs s b (restrict r m i) (g i) := by
      simp only [restrict,g]
      split
      · exact h i
      · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    have gz (i : ℕ) (hi : n ≤ i) : g i = 0 := by simp [g,zero i hi]
    have a := ih (t:=t) hc hg gz
    simpa only [coord,mass,fixed,g,mul_ite,ite_mul,mul_zero,zero_mul] using a

end Plan
variable {w n d b t : ℕ} {xs : List ℝ} {g : List ℕ} {v r : List ℤ} {p : Plan}

theorem positive_fixed {c : ℕ}
    (psd : Zonal.PSD (range n) (fun i j => (Gram.entry 202 g i j : ℝ)))
    (col : rangeOK (colOK w d p v) 0 n = true)
    (row : rangeOK (rowOK g n v r) 0 n = true)
    (hw : 0 < w)
    (hf : Fits w c) (hc : p.mass*(n*(2^202*p.mass)) ≤ c) :
    Nonnegative w (d+d) (p.mass*(n*(2^202*p.mass))) (p.fixed w 6 d c d (rvec n r)) := by
  intro xs len
  let a := fun i => p.coord xs i d
  let f := fun i => if i < n then ∑ j ∈ range n, (Gram.entry 202 g i j:ℝ) * a j else 0
  have hv (i : ℕ) (hi : i<n) : Rep w xs d p.mass (atI v i) (a i) := by
    have t := (rangeOK_iff _ _ _).mp col i hi
    simp only [zero_add,colOK,decide_eq_true_eq] at t
    have h := p.projected_rep (w:=w) (xs:=xs) (d:=d) i
    unfold Plan.projected at h
    rw [len,show List.replicate 6 (0:ℕ) = [0,0,0,0,0,0] from rfl,t] at h
    exact h
  have hr (i : ℕ) : Rep w xs d (n*(2^202*p.mass)) (rvec n r i) (f i) := by
    simp only [rvec,Nat.blt_eq,f]
    split
    · rename_i hi
      have t := (rangeOK_iff _ _ _).mp row i hi
      simp only [zero_add,rowOK,decide_eq_true_eq] at t
      rw [← t]
      exact dot_rep _ _ hv
    · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  have hz (i : ℕ) (hi : n ≤ i) : f i = 0 := if_neg (not_lt_of_ge hi)
  have h := Plan.fixed_contract p (t:=d) hw hf hc hr hz
  rw [len] at h
  refine ⟨_,?_,h⟩
  refine (psd a).trans (le_of_eq ?_)
  refine sum_congr rfl fun i hi => ?_
  simp only [f,if_pos (mem_range.mp hi),mul_sum,a]
  exact sum_congr rfl fun j hj => by ring

#print axioms positive_fixed
end D4.Seed
