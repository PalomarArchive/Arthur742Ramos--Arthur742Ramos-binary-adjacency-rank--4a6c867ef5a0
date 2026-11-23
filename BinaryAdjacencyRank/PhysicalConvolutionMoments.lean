module

public import BinaryAdjacencyRank.ConvolutionFlattening
public import BinaryAdjacencyRank.PhysicalMass

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual physical even Fourier moment is bounded from a uniform
coset-mass estimate. Weighted BSG/PFR and dyadic flattening are supplied by
the preceding proved chain, not included among the hypotheses. -/
theorem physical_even_moment_of_coset_mass {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      ((X.filter (fun v => f v - a ∈ H)).card : ℝ) / X.card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k : ℕ) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X L| ^ (2 * 2 ^ k)) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam) := by
  let μ := physicalBinaryLaw f X
  have hμ := physicalBinaryLaw_nonneg f X
  have hmass := sum_physicalBinaryLaw f X hX
  have hcosetμ (H : Submodule (ZMod 2) E) (a : E) :
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)) := by
    rw [physicalBinaryLaw_event_mass]
    exact hcoset H a
  have he := dyadic_convolution_energy_bound μ hμ hmass lam b hlam hlam₁ hb hcosetμ k
  have hpowmass := sum_countingConvolutionPower μ hmass (2 ^ k)
  have hnormpos := probability_squared_norm_pos (countingConvolutionPower μ (2 ^ k)) hpowmass
  have hQ : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  calc
    _ = (Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2 := by
      rw [physicalBinaryLaw_even_moment, binary_dual_card]
    _ = Real.exp (Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2)) :=
      (Real.exp_log (mul_pos hQ hnormpos)).symm
    _ ≤ _ := Real.exp_le_exp.mpr he

end BinaryAdjacencyRank
