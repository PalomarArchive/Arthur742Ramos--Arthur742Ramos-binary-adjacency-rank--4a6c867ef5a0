module

public import BinaryAdjacencyRank.EnergyRecurrence

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The dyadic convolution energy estimate from an explicit logarithmic
flattening inequality. The required weighted BSG/PFR lower bound on the
logarithmic norm quotient is stated as a hypothesis. -/
theorem dyadic_convolution_energy_of_flattening {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (hflatten : ∀ m : ℕ, 0 < m →
      a * Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ m x ^ 2) - B ≤
        Real.log ((∑ x : E, countingConvolutionPower μ m x ^ 2) /
          (∑ x : E, countingConvolutionPower μ (2 * m) x ^ 2))) (k : ℕ) :
    Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
      Real.exp (-a * k) * Real.log (Fintype.card E) + B / a := by
  let energy := fun n : ℕ => Real.log ((Fintype.card E : ℝ) *
    ∑ x : E, countingConvolutionPower μ (2 ^ n) x ^ 2)
  have hnonneg (n : ℕ) := countingConvolutionPower_nonneg μ hμ n
  have hprob (n : ℕ) := sum_countingConvolutionPower μ hmass n
  have hstep (n : ℕ) : energy (n + 1) ≤ (1 - a) * energy n + B := by
    let m := 2 ^ n
    have hm : 0 < m := by dsimp [m]; positivity
    have hdouble : countingConvolutionPower μ (2 * m) =
        countingConvolution (countingConvolutionPower μ m) (countingConvolutionPower μ m) := by
      rw [two_mul]
      exact countingConvolutionPower_add μ m m
    have hdrop := (counting_doubling_energy_drop (countingConvolutionPower μ m)
      (hnonneg m) (hprob m)).2
    rw [← hdouble] at hdrop
    have hflat := hflatten m hm
    have hpow : 2 ^ (n + 1) = 2 * m := by dsimp [m]; ring
    change Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ (n + 1)) x ^ 2) ≤ _
    rw [hpow, hdrop]
    change Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ m x ^ 2) - _ ≤ _
    dsimp only [energy]
    dsimp only [m] at hflat ⊢
    nlinarith only [hflat]
  have hb := probability_energy_bounds (countingConvolutionPower μ 1) (hnonneg 1) (hprob 1)
  have hE₀ : 0 ≤ energy 0 := by simpa only [energy, pow_zero] using hb.1
  have hE₁ : energy 0 ≤ Real.log (Fintype.card E) := by simpa only [energy, pow_zero] using hb.2
  exact (energy_recurrence_exp_bound energy a B ha ha₁ hB hE₀ hstep k).trans
    (add_le_add (mul_le_mul_of_nonneg_left hE₁ (Real.exp_pos _).le) le_rfl)

end BinaryAdjacencyRank
