import CreditTag
import CreditWeights

/-! # Split the actual six slacks by their closed bands

The same index filter chooses loose variables in the formal polynomial
and loose slacks at the real point. The two lists recover every
coordinate with its full multiplicity, including repeated values.
-/
namespace D4.Pin.Charge.Quartet
open Band Six Six.Frac
variable {α β : Type}

def pick (b : Bool) : List Band → List α → List α
  | i::is, x::xs =>
    if decide (i = loose) = b then x :: pick b is xs else pick b is xs
  | _, _ => []

lemma pick_map (b : Bool) (is : List Band) (f : α → β) (xs : List α) :
    (pick b is xs).map f = pick b is (xs.map f) := by
  induction is generalizing xs with
  | nil => simp [pick]
  | cons i is ih =>
    cases xs with
    | nil => simp [pick]
    | cons x xs =>
      rw [pick,List.map_cons,pick]
      split <;> simp only [List.map_cons,ih]

noncomputable section
variable {is : List Band} {xs : List ℝ}

theorem partition (h : List.Forall₂ Band.Hit is xs) :
    ((pick true is (xs.map slack) ++ pick false is (xs.map slack)).Perm (xs.map slack)) ∧
    (∀ v ∈ pick true is (xs.map slack), gap ≤ v) ∧
    (∀ v ∈ pick false is (xs.map slack), |v| ≤ gap) := by
  induction h with
  | nil => simp [pick]
  | @cons i x is xs hit _ ih =>
    obtain ⟨p,g,h⟩ := ih
    have a := hit.2
    by_cases e : i = loose
    · simp only [e,if_true] at a
      simp only [List.map_cons,pick,e,decide_true,if_true,Bool.true_eq_false,if_false,
        List.cons_append]
      exact ⟨p.cons _,List.forall_mem_cons.mpr ⟨a,g⟩,h⟩
    · simp only [if_neg e] at a
      simp only [List.map_cons,pick,decide_eq_false e,Bool.false_eq_true,if_false,if_true]
      exact ⟨List.perm_middle.trans (p.cons _),g,List.forall_mem_cons.mpr ⟨a,h⟩⟩

theorem inside_all {t : Pattern} {s : Points} (h : inside t s) :
    List.Forall₂ Band.Hit t.list s.list := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact .cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil)))))

def observe (s : Points) := atR s.x s.y s.z s.u s.v s.w
end

def pool := S4.cube.map (S4.slack 1 2)
def free (t : Pattern) := pick true t.list pool
def fixed (t : Pattern) := pick false t.list pool

noncomputable section

theorem pool_eq (s : Points) : pool.map (observe s) = s.list.map slack := by
  simp only [pool,S4.cube,List.map_cons,List.map_nil,observe,
    S4.slack_eq _ _ _ _ _ _ (by decide : 0 < 2),ofInt_eq,
    eval_X0,eval_X1,eval_X2,eval_X3,eval_X4,eval_X5,slack,SixPack.list,Nat.cast_one,Nat.cast_ofNat]

theorem split_pool {t : Pattern} {s : Points} (h : inside t s) :
    (((free t).map (observe s) ++ (fixed t).map (observe s)).Perm (s.list.map slack)) ∧
    (∀ v ∈ (free t).map (observe s), gap ≤ v) ∧
    (∀ v ∈ (fixed t).map (observe s), |v| ≤ gap) := by
  simp only [free,fixed,pick_map,pool_eq]
  exact partition (inside_all h)

#print axioms split_pool
end
end D4.Pin.Charge.Quartet
