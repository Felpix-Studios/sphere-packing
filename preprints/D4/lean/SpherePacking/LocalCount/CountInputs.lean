import CountCosts
import PriceII

/-! `Short.Inputs` records dispersion (`full`), the marked estimate
    (`marked`) and the harmonic upper bound (`upper`) for a star.
    `Marked.Payload` bounds the net contribution from below by `lower`
    and the quartet error from above by `fee`. -/
noncomputable section
namespace D4
namespace Marked
open Finset
variable {ι : Type*} [DecidableEq ι]

def Payload (P Q : Finset ι) (t : ι → ι → ℝ) (c b₀ b₁ lower fee : ℝ) (v : ℝ → ℝ) :=
  ∀ a : ι → ℝ, (∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1) →
    between P t c → between Q t (3/4) →
    (∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1-a j)*b₀ + a j*b₁) →
    ∃ d, Signs P Q t a d v ∧ lower ≤ net d ∧ d.e₄ ≤ fee

theorem Payload.rows {P Q : Finset ι} {t : ι → ι → ℝ}
    {c b₀ b₁ lower fee L : ℝ} {v : ℝ → ℝ}
    (h : Payload P Q t c b₀ b₁ lower fee v)
    (gain : L < lower - 10626*fee) : Rows P Q t c b₀ b₁ L v := by
  intro a pos cp cq mix
  obtain ⟨d,r,g,f⟩ := h a pos cp cq mix
  exact ⟨d,r,by linarith only [g,f,gain]⟩

end Marked

namespace Short
open Finset
variable {ι : Type*} [DecidableEq ι]

structure Inputs (S : Finset ι) (t : ι → ι → ℝ) : Prop where
  full : ∀ b, Feasible S t b → mass S b = 24 → S.card ≤ 78 →
    ∃ d, FullSupport.Signs S (fun i => (b i)^3) d
  marked : ∀ P Q, P ∪ Q = S → Disjoint P Q → P.card = 24 → Q.card ≤ 54 →
    Marked.Payload P Q t 0.514846 0.70741 0.59407 Costs.netII Costs.feeII PriceII.V
  upper : ∀ P ⊆ S, P.card = 24 → between P t 0.503 → ∃ d, Angular.Upper P t d

variable {S : Finset ι} {t : ι → ι → ℝ} {regular : Prop} {b : ι → ℝ}

#print axioms Marked.Payload.rows
end Short
end D4
