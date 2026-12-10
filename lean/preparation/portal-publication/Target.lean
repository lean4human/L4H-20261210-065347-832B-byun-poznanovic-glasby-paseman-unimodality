import Mathlib

/-- The sum of the powered, weighted binomial terms in row n through index r. -/
noncomputable def ByunPoznanovicPoweredRatio.powerSum (n r ell : ℕ) (a : ℝ) : ℝ :=
  (Finset.range (r + 1)).sum fun i => ((Nat.choose n i : ℝ) * a ^ i) ^ ell

/-- Equation (1.4), with the complete row r in the denominator. -/
noncomputable def ByunPoznanovicPoweredRatio.ratio (m ell : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ByunPoznanovicPoweredRatio.powerSum m r ell a /
    ByunPoznanovicPoweredRatio.powerSum r r ell a

/-- Conjecture 1.1(a) of arXiv:2604.14639v1. -/
def wishpool_target_prop : Prop :=
  ∀ (m ell : ℕ) (a : ℝ), 0 < m → 0 < ell → 0 < a →
    let R := ByunPoznanovicPoweredRatio.ratio m ell a
    ∃ k : ℕ, k ≤ m ∧
      (∀ r : ℕ, r < k → R r ≤ R (r + 1)) ∧
      (∀ r : ℕ, k ≤ r → r < m → R (r + 1) ≤ R r)
