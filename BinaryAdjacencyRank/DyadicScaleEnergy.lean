module

public import BinaryAdjacencyRank.DyadicScale

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Translate the dyadic-stage decay into the logarithmic r scale used
in the manuscript, with an explicit absolute prefactor. -/
theorem dyadic_decay_log_scale (lam r : ℝ) (k : ℕ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hk : Real.log r / 2 - 1 ≤ (k : ℝ)) :
    Real.exp (-lam * k / 120000) ≤ Real.exp 1 * Real.exp (-lam * Real.log r / 240000) := by
  have hh := mul_le_mul_of_nonneg_left hk hlam
  have harg : -lam * (k : ℝ) / 120000 ≤ 1 - lam * Real.log r / 240000 := by
    nlinarith only [hh, hlam₁]
  calc
    _ ≤ Real.exp (1 - lam * Real.log r / 240000) := Real.exp_le_exp.mpr harg
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The energy bound at the literal largest dyadic scale below sqrt(r).
The explicit rate is exp(-lam*log(r)/240000). -/
theorem exists_sqrt_dyadic_energy_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b r : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ))) :
    ∃ k : ℕ, (2 : ℝ) ^ (2 * k) ≤ r ∧ r < 4 * (2 : ℝ) ^ (2 * k) ∧
      Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
        Real.exp 1 * Real.log (Fintype.card E) * Real.exp (-lam * Real.log r / 240000) +
          (b + 120000) / lam := by
  obtain ⟨k, hlow, hhigh, hlog⟩ := exists_dyadic_square_scale r hr
  have h := dyadic_convolution_energy_bound μ hμ hmass lam b hlam hlam₁ hb hcoset k
  have hdecay := dyadic_decay_log_scale lam r k hlam.le hlam₁ hlog
  have hlogQ : 0 ≤ Real.log (Fintype.card E : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine ⟨k, hlow, hhigh, h.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right hdecay hlogQ
  nlinarith only [hh]

end BinaryAdjacencyRank
