import SpinRadix

/-! Addition and arithmetic reindexing of packed radial data. Every
operation preserves the value for an arbitrary angular evaluator. -/
namespace D4.Kernel.Pack
set_option maxHeartbeats 1200000

inductive Series (w : ℕ) (u v : ℝ) (F : ℕ → ℝ) : Grid → ℕ → ℝ → Prop
  | nil (b : ℕ) : Series w u v F [] b 0
  | cons {k b c d : ℕ} {z : ℤ} {x y : ℝ} {s : Grid} :
    Rad w u v 8 8 b z x → Series w u v F s c y →
    b+c ≤ d → Series w u v F ((k,z)::s) d (x*F k + y)

variable {w b c d : ℕ} {u v x y : ℝ} {F : ℕ → ℝ} {p q : Grid}

theorem Series.inc (h : Series w u v F p b x) (a : b ≤ d) :
    Series w u v F p d x := by
  cases h with
  | nil => exact .nil _
  | cons e r t => exact .cons e r (t.trans a)

theorem Series.one {z : ℤ} (h : Rad w u v 8 8 b z x) (F : ℕ → ℝ) (k : ℕ) :
    Series w u v F (place z k) b (x*F k) := by
  simpa [place] using (Series.cons (k:=k) h (Series.nil (F:=F) 0) (le_refl (b+0)))

theorem Series.append (h : Series w u v F p b x) (r : Series w u v F q c y) :
    Series w u v F (p++q) (b+c) (x+y) := by
  induction h with
  | nil => rw [List.nil_append,zero_add]; exact r.inc (by omega)
  | cons e _ t s =>
    rw [List.cons_append,add_assoc]
    exact .cons e s (by omega)

theorem Series.merge (h : Series w u v F p b x) (r : Series w u v F q c y) (n : ℕ) :
    Series w u v F (Pack.merge n p q) (b+c) (x+y) := by
  induction n generalizing p q b c x y with
  | zero => exact h.append r
  | succ n ih =>
    cases h with
    | nil => rw [Pack.merge,zero_add]; exact r.inc (by omega)
    | @cons k a e g z t l p j f m =>
      cases r with
      | nil =>
        rw [Pack.merge,add_zero]
        · exact (Series.cons j f m).inc (by omega)
        · simp
      | @cons k' a' e' g' z' t' l' p' j' f' m' =>
        rw [Pack.merge]
        dsimp only
        split
        · rename_i he
          have eq : k = k' := Nat.beq_eq.mp he
          subst k'
          rw [add_add_add_comm,← add_mul]
          exact .cons (j.add j') (ih f f') (by omega)
        · split
          · rw [add_assoc]
            exact .cons j (ih f (.cons j' f' m')) (by omega)
          · rw [add_comm (t*F k + l),add_assoc (t'*F k'), add_comm l']
            exact .cons j' (ih (.cons j f m) f') (by omega)

theorem Series.plus (h : Series w u v F p b x) (r : Series w u v F q c y) :
    Series w u v F (Pack.plus p q) (b+c) (x+y) := h.merge r _

theorem Series.collect {α : Type} {f : α → Grid} {z : α → ℝ} (s : List α)
    (h : ∀ i ∈ s, Series w u v F (f i) b (z i)) :
    Series w u v F (Pack.collect f s) (s.length*b) ((s.map z).sum) := by
  induction s with
  | nil => exact .nil _
  | cons a s ih =>
    simp only [Pack.collect,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact ((h a List.mem_cons_self).plus (ih fun i hi => h i (List.mem_cons_of_mem _ hi))).inc
      (by omega)

theorem Series.gather {α : Type} {f : α → Grid} {z : α → ℝ} (s : List α)
    (h : ∀ i ∈ s, Series w u v F (f i) b (z i)) (n : ℕ) :
    Series w u v F (Pack.gather f n s) (s.length*b) ((s.map z).sum) := by
  induction n generalizing s with
  | zero => exact Series.collect s h
  | succ n ih =>
    match s with
    | [] => exact .nil _
    | [x] => simpa [Pack.gather] using h x List.mem_cons_self
    | x::y::xs =>
      let s := x::y::xs
      let k := s.length / 2
      have a := ih (s.take k) (fun i hi => h i (List.mem_of_mem_take hi))
      have t := ih (s.drop k) (fun i hi => h i (List.mem_of_mem_drop hi))
      have r := a.plus t
      rw [← Nat.add_mul,← List.length_append,← List.sum_append,← List.map_append,
        List.take_append_drop] at r
      rw [Pack.gather]
      exact r

theorem Series.parts {α : Type} {f : α → Grid} {z : α → ℝ} (s : List α)
    (h : ∀ i ∈ s, Series w u v F (f i) b (z i)) :
    Series w u v F (Pack.parts f s) (s.length*b) ((s.map z).sum) := Series.gather s h _

def vanishing (s : Grid) := s.all (fun i => i.2 == 0)

theorem Series.zero (h : Series w u v F p b x) (a : vanishing p = true) (e : b < 2^w) :
    x = 0 := by
  induction h with
  | nil => rfl
  | cons g _ _ ih =>
    simp only [vanishing,List.all_cons,Bool.and_eq_true,beq_iff_eq] at a
    obtain ⟨rfl,ha⟩ := a
    rw [g.vanish (by omega),ih ha (by omega),zero_mul,add_zero]

#print axioms Series.zero
#print axioms Series.parts
end D4.Kernel.Pack
