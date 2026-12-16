import SpinChangeProof
import SpinBlockProof

/-! Assembly, change of variables and normalization of a whole bank. -/
namespace D4.Kernel.Pack
open Spin.Sparse
set_option maxHeartbeats 1600000

def agrees : Grid → Grid → Bool
  | [], [] => true
  | (k,x)::s, (i,y)::t => Nat.beq k i && x == y && agrees s t
  | _, _ => false

theorem agrees_eq {s t : Grid} (h : agrees s t = true) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [agrees]
  | cons u s ih =>
    cases t with
    | nil => simp [agrees] at h
    | cons v t =>
      simp only [agrees,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 h.1.2) (ih h.2)

def accepts (T : Grid → Grid) (s t : Grid) := small s && agrees (T s) t

def built (p q : Bool) (L : List Packed.Spin) (s : Grid) :=
  L.all (bounded p q) && agrees (parts (chunk (width p q) p q) L) s

noncomputable section
variable {p q : Bool} {L K : List Packed.Spin} {s t r b c d : Grid}
  {w m : ℕ} {u v x : ℝ} {F G : ℕ → ℝ} {T : ℕ × ℤ → Grid}

def Assembled (p q : Bool) (L : List Packed.Spin) (s : Grid) : Prop :=
  ∀ u v A B C D : ℝ, Series (width p q) u v (angular A B C D)
    s (L.length*blockCost p q)
    (L.map (fun z => Six.eval u v A B C D (rawGrid raw14 z p q))).sum

theorem built_ok (h : built p q L s = true) : Assembled p q L s := by
  intro u v A B C D
  simp only [built,Bool.and_eq_true,List.all_eq_true] at h
  rw [← agrees_eq h.2]
  exact Series.parts _ (fun z hz => matrix_ok (h.1 z hz) _ _ _ _ _ _ _)

theorem Assembled.join (a : Assembled p q L s) (e : Assembled p q K t)
    (h : agrees (plus s t) r = true) : Assembled p q (L++K) r := by
  intro u v A B C D
  rw [← agrees_eq h,List.length_append,List.map_append,List.sum_append,Nat.add_mul]
  exact (a _ _ _ _ _ _).plus (e _ _ _ _ _ _)

theorem accepted (a : Series w u v F s m x) (f : Preserves w u v F G w' T)
    (h : accepts (parts T) s t = true) : Series w u v G t (m*w') x := by
  simp only [accepts,Bool.and_eq_true] at h
  rw [← agrees_eq h.2]
  exact a.push h.1 f

def afterCost (m : ℕ) := m*2^14*2^14*1*2^14*2^14

theorem angular_pass (a : Assembled p q L s)
    (fst : accepts (change false) s t = true)
    (snd : accepts (change true) t r = true)
    (mid : accepts pivot r b = true)
    (third : accepts (change false) b c = true)
    (last : accepts (change true) c d = true)
    (u v A B C D : ℝ) :
    Series (width p q) u v (angular A B C D) d (afterCost (L.length*blockCost p q))
      (L.map (fun z => Six.eval u v (A+B+C+D) (A+B-C-D) (A-B+C-D) (A-B-C+D)
        (rawGrid raw14 z p q))).sum := by
  rw [show A+B+C+D=A+B+(C+D) by ring,show A+B-C-D=A+B-(C+D) by ring,
    show A-B+C-D=A-B+(C-D) by ring,show A-B-C+D=A-B-(C-D) by ring]
  let w := width p q
  have z := a u v (A+B+(C+D)) (A+B-(C+D)) (A-B+(C-D)) (A-B-(C-D))
  have z₁ := accepted z (left_change w u v (A+B) (C+D) (A-B+(C-D)) (A-B-(C-D))) fst
  have z₂ := accepted z₁ (right_change w u v (A+B) (C+D) (A-B) (C-D)) snd
  have z₃ := accepted z₂ (pivot_change w u v (A+B) (A-B) (C+D) (C-D)) mid
  have z₄ := accepted z₃ (left_change w u v A B (C+D) (C-D)) third
  exact accepted z₄ (right_change w u v A B C D) last

#print axioms built_ok
#print axioms angular_pass
end
end D4.Kernel.Pack
