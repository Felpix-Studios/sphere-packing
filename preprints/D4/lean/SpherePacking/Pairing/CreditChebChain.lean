import CreditChebOps

namespace D4.Seed.Spectral
theorem chain {w b d m M a₀ a₁ a₂ a₃ a₄ a₅ a₆ c : Nat} {z : Int}
    {k₁ k₂ k₃ k₄ k₅ k₆ : Key}
    (hm : budget b d m = M)
    (h₀ : unpin w M d m z = a₀)
    (h₁ : pass w M d 0 k₁ a₀ = a₁)
    (h₂ : pass w M d 1 k₂ a₁ = a₂)
    (h₃ : pass w M d 2 k₃ a₂ = a₃)
    (h₄ : pass w M d 3 k₄ a₃ = a₄)
    (h₅ : pass w M d 4 k₅ a₄ = a₅)
    (h₆ : last w M d k₆ a₅ = a₆)
    (h₇ : cost w M 6 d a₆ = c) :
    charge w d b m z k₁ k₂ k₃ k₄ k₅ k₆ = c := by
  simp only [charge,hm,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
#print axioms chain
end D4.Seed.Spectral
