import CreditTag

/-! # Complete quartet tag reduction
Exactly 729 six-letter words. Under the adjacent site transpositions
each reaches either a price-free case, one of two impossible triangles,
or one of nineteen representatives. -/
namespace D4.Pin.Charge.Quartet
open Band Finset

noncomputable section
open Six Six.Frac

def values (A : ℕ → Frac) (s : Points) (j : ℕ) :=
  atR s.x s.y s.z s.u s.v s.w (S4.sym4 (A j))
def quoteOK (A : ℕ → Frac) (t : Pattern) :=
  ∀ s : Points, valid s → inside t s →
    -bill (s.list.map slack) (values A s) ≤ amount s.list / 1600

variable {A : ℕ → Frac} {t : Pattern}

lemma quote_perm (s b : Points) (p : b.list.Perm s.list) (v : values A b = values A s)
    (h : -bill (b.list.map slack) (values A b) ≤ amount b.list/1600) :
    -bill (s.list.map slack) (values A s) ≤ amount s.list/1600 := by
  unfold amount at *
  rwa [v,bill_perm (p.map slack),(p.map excess).sum_eq] at h

lemma pull1 (g : quoteOK A t.sw1) : quoteOK A t := by
  intro s h z
  obtain ⟨a,b,c,d,e,f⟩ := z
  refine quote_perm s s.sw1 ?_ ?_ (g s.sw1 (S4.swap12 h) ⟨a,d,e,b,c,f⟩)
  · exact (List.perm_append_comm_assoc [s.u,s.v] [s.y,s.z] [s.w]).cons s.x
  · exact funext fun j => S4.inv12 _ _ _ _ _ _ _

lemma pull2 (g : quoteOK A t.sw2) : quoteOK A t := by
  intro s h z
  obtain ⟨a,b,c,d,e,f⟩ := z
  refine quote_perm s s.sw2 ?_ ?_ (g s.sw2 (S4.swap23 h) ⟨b,a,c,d,f,e⟩)
  · exact (List.Perm.swap s.x s.y [s.z,s.u,s.w,s.v]).trans
      (((List.Perm.swap s.v s.w []).cons s.u).cons s.z |>.cons s.y |>.cons s.x)
  · exact funext fun j => S4.inv23 _ _ _ _ _ _ _

lemma pull3 (g : quoteOK A t.sw3) : quoteOK A t := by
  intro s h z
  obtain ⟨a,b,c,d,e,f⟩ := z
  refine quote_perm s s.sw3 ?_ ?_ (g s.sw3 (S4.swap34 h) ⟨a,c,b,e,d,f⟩)
  · exact ((List.Perm.swap s.y s.z [s.v,s.u,s.w]).trans
      (((List.Perm.swap s.u s.v [s.w]).cons s.z).cons s.y)).cons s.x
  · exact funext fun j => S4.inv34 _ _ _ _ _ _ _

theorem seed_ok (ga : ∀ s j, j ∈ range 6 → 0 ≤ values A s j)
    (g : ∀ t ∈ cases19, quoteOK A t) (h : seed t = true) : quoteOK A t := by
  rw [seed,decide_eq_true_eq] at h
  rcases h with no|⟨b,d⟩|⟨a,b,d⟩|good
  · intro s _ z
    obtain ⟨x,y,w,u,v,r⟩ := z
    simp only [SixPack.list,List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    apply unpriced _ (ga s)
    simp only [SixPack.list,List.mem_cons,List.not_mem_nil,or_false]
    rintro x' (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact Band.no_plus (Ne.symm no.1) x
    · exact Band.no_plus (Ne.symm no.2.1) y
    · exact Band.no_plus (Ne.symm no.2.2.1) w
    · exact Band.no_plus (Ne.symm no.2.2.2.1) u
    · exact Band.no_plus (Ne.symm no.2.2.2.2.1) v
    · exact Band.no_plus (Ne.symm no.2.2.2.2.2) r
  · intro s sh z
    obtain ⟨_,y,_,u,_,_⟩ := z
    rw [b] at y
    rw [d] at u
    exact (negneg (sh.left s.x (by simp)) (sh.right s.x (by simp))
      (minors_nonneg sh).1 (Band.minus_hit y) (Band.minus_hit u)).elim
  · intro s sh z
    obtain ⟨x,y,_,u,_,_⟩ := z
    rw [a] at x
    rw [b] at y
    rw [d] at u
    exact (negpospos (sh.left s.x (by simp)) (sh.right s.x (by simp))
      (minors_nonneg sh).1 (Band.minus_hit x) (Band.plus_hit y) (Band.plus_hit u)).elim
  exact g t good

theorem all_ok (ga : ∀ s j, j ∈ range 6 → 0 ≤ values A s j)
    (g : ∀ t ∈ cases19, quoteOK A t) (t : Pattern) : quoteOK A t := by
  have h₂ (r : Pattern) (h : two r = true) : quoteOK A r := by
    rw [two,Bool.or_eq_true] at h
    exact h.elim (seed_ok ga g) (fun k => pull1 (seed_ok ga g k))
  have h₃ (r : Pattern) (h : three r = true) : quoteOK A r := by
    simp only [three,Bool.or_eq_true] at h
    rcases h with (p|p)|p
    · exact h₂ _ p
    · exact pull2 (h₂ _ p)
    · exact pull1 (pull2 (h₂ _ p))
  have v : orbit t = true := inventory t.x t.y t.z t.u t.v t.w
  simp only [orbit,Bool.or_eq_true] at v
  rcases v with ((p|p)|p)|p
  · exact h₃ _ p
  · exact pull3 (h₃ _ p)
  · exact pull2 (pull3 (h₃ _ p))
  · exact pull1 (pull2 (pull3 (h₃ _ p)))

#print axioms inventory
#print axioms all_ok
end
end D4.Pin.Charge.Quartet
