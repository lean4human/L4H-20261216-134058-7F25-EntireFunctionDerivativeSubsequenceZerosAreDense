import Mathlib

def wishpool_target_prop : Prop := (
∃ f : ℂ → ℂ,
  Differentiable ℂ f ∧
  (¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, p.eval z = f z) ∧
  ∀ s : ℕ → ℕ, StrictMono s →
    Dense {z : ℂ | ∃ k : ℕ, iteratedDeriv (s k) f z = 0}

)
