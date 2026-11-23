module
public import BinaryAdjacencyRank.ExponentialTailMoment
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The proved exceptional exponential moment controls exactly the binary
inflation factor in the averaged candidate atom bound. -/
theorem binary_inflation_moment_from_exceptional {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell : ℕ) (η : ℝ)
    (herror : (∑ x : Ω, if 0 < W x then
      μ x*Real.exp ((((ell-1 : ℕ) : ℝ)*Real.log 2)*W x) else 0) ≤ η) :
    (∑ x : Ω, μ x*(2 : ℝ)^(W x*(ell-1))) ≤ 1+η := by
  have hh := exponential_moment_le_one_add_exceptional μ W hμ hmass
    (((ell-1 : ℕ) : ℝ)*Real.log 2) η herror
  have hp (w : ℕ) : Real.exp ((((ell-1 : ℕ) : ℝ)*Real.log 2)*w) = (2 : ℝ)^(w*(ell-1)) := by
    rw [mul_comm (((ell-1 : ℕ) : ℝ)*Real.log 2) (w : ℝ),Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2),← pow_mul,Nat.mul_comm (ell-1) w]
  simpa only [hp] using hh
end BinaryAdjacencyRank
