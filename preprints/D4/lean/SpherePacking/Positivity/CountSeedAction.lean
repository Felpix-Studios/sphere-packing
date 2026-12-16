import CountSeedMonomial

/-! Two evaluations of one linear map.
    A projection extracts its value on a coordinate vector. A contraction
    applies it to a vector of packed polynomials. -/

namespace D4.Seed.Plan
open Finset

noncomputable def coord (xs : List ℝ) (i : ℕ) : Plan → ℕ → ℝ
  | .term j c, 0 => if Nat.beq j i then c else 0
  | .term .., _+1 => 0
  | .add p q, t => p.coord xs i t + q.coord xs i t
  | .mul _ _, 0 => 0
  | .mul j p, t+1 => var xs j * p.coord xs i t
  | .keep m p, t => if Nat.testBit m i then p.coord xs i t else 0

variable {w d : ℕ} {xs : List ℝ} {es : List ℕ}

theorem project (p : Plan) (i t : ℕ) (hl : es.length = xs.length) (hs : es.sum+t ≤ d) :
    Rep w xs d p.mass (p.column w d i t es) (mon xs es * p.coord xs i t) := by
  induction p generalizing t es with
  | term j c =>
    cases t with
    | zero =>
      simp only [column,coord,mass]
      split
      · exact Rep.monomial w xs es hl d hs c
      · rw [mul_zero]
        exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    | succ t =>
      simp only [column,coord,mul_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  | add p q ph qh =>
    rw [column,coord,mul_add]
    exact (ph t hl hs).add (qh t hl hs)
  | mul j p ih =>
    cases t with
    | zero =>
      simp only [column,coord,mul_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    | succ t =>
      have l : (inc es j).length = xs.length := (inc_length _ _).trans hl
      have h := ih t l (by have := inc_sum es j; omega)
      rw [mon_inc xs es hl j,mul_assoc] at h
      exact h
  | keep m p ih =>
    simp only [column,coord]
    split
    · exact ih t hl hs
    · rw [mul_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)

def projected (p : Plan) (w n d i : ℕ) := p.column w d i d (List.replicate n 0)

theorem projected_rep (p : Plan) (i : ℕ) :
    Rep w xs d p.mass (p.projected w xs.length d i) (p.coord xs i d) := by
  simpa only [projected,mon_start,one_mul] using
    (p.project (w:=w) (xs:=xs) (d:=d) (es:=List.replicate xs.length 0)
      i d (by simp) (by simp))

variable {r : ℕ → ℤ} {f : ℕ → ℝ} {n s b t : ℕ}

theorem contract (p : Plan) (hw : 0 < w) (hf : Fits w (p.mass*b))
    (h : ∀ i, Rep w xs s b (r i) (f i))
    (zero : ∀ i, n ≤ i → f i = 0) :
    Rep w xs (s+t) (p.mass*b) (p.output w xs.length s t r)
      (∑ i ∈ range n, p.coord xs i t * f i) := by
  induction p generalizing r f t with
  | term j c =>
    cases t with
    | zero =>
      simp only [output,coord,Nat.beq_eq,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range]
      have hj : (if j < n then (c:ℝ) * f j else 0) = (c:ℝ) * f j := by
        split
        · rfl
        · rename_i he
          rw [zero j (by omega), mul_zero]
      rw [hj]
      exact (h j).scale c
    | succ t =>
      simp only [output,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  | add p q ph qh =>
    change Fits w ((p.mass+q.mass)*b) at hf
    rw [add_mul] at hf
    have hl : Fits w (p.mass*b) := by unfold Fits at *; omega
    have hr : Fits w (q.mass*b) := by unfold Fits at *; omega
    rw [show (Plan.add p q).mass = p.mass + q.mass from rfl,add_mul]
    simp only [output,coord,add_mul,sum_add_distrib]
    exact (ph (t:=t) hl h zero).add (qh (t:=t) hr h zero)
  | mul j p ih =>
    cases t with
    | zero =>
      simp only [output,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    | succ t =>
      simp only [output,coord,mul_assoc,← mul_sum]
      exact (ih hf h zero).bump hw hf j
  | keep m p ih =>
    let g := fun i => if m.testBit i then f i else 0
    have hg (i : ℕ) : Rep w xs s b (restrict r m i) (g i) := by
      simp only [restrict,g]
      split
      · exact h i
      · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    have gz (i : ℕ) (hi : n ≤ i) : g i = 0 := by simp [g,zero i hi]
    have a := ih (t:=t) hf hg gz
    simpa only [coord,mass,output,g,mul_ite,ite_mul,mul_zero,zero_mul] using a

#print axioms projected_rep
#print axioms contract
end D4.Seed.Plan
