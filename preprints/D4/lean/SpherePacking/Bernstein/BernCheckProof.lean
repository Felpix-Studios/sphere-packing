import BernCheck
import BernWide

namespace D4.BernBlock.Task

theorem Closed.valid {t : Task} (h : Closed t) (hd : 0 < t.d) :
    Valid t.w t.a t.d t.I t.J t.K t.q := by
  induction h with
  | leaf f ok => exact sound (fuel:=f) hd ok
  | shift _ ih => exact rotate (ih hd)
  | @join b h1 h2 l r =>
    have h : 0 < 2 * b.d := Nat.mul_pos (by decide : 0 < 2) hd
    exact @step b.w b.d b.q b.a b.I b.J b.K hd (l h) (r h)

theorem Closed.wide {w b d q : ℕ} {I J K : Edge} (hw : w ≤ b) (hd : 0 < d)
    (h : Closed ⟨w,.x,d,I,J,K,narrow b w q⟩) :
    Valid b .x d I J K q :=
  widen hw (h.valid hd)

#print axioms Closed.wide
end D4.BernBlock.Task
