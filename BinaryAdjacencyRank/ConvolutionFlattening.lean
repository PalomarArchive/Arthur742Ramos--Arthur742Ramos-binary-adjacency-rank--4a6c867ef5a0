module

public import BinaryAdjacencyRank.WeightedLossLogs
public import BinaryAdjacencyRank.DyadicEnergy

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every positive convolution power inherits the subspace-coset mass
bound needed by the weighted flattening theorem. -/
theorem convolutionPower_subspace_mass_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (m : ℕ) (hm : 0 < m) (H : Submodule (ZMod 2) E) :
    (∑ x : E, if x ∈ H then countingConvolutionPower μ m x else 0) ≤
      Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simpa only [sub_zero, SetLike.mem_coe] using countingConvolutionPower_translate_mass_le μ (H : Set E) _
    hμ hmass (hcoset H) n 0

/-- The weighted BSG/PFR theorem supplies the actual logarithmic norm-drop
inequality for every positive convolution power. -/
theorem convolutionPower_log_flattening {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (m : ℕ) (hm : 0 < m) :
    (lam / 120000) * Real.log ((Fintype.card E : ℝ) *
      ∑ x : E, countingConvolutionPower μ m x ^ 2) - (b / 120000 + 1) ≤
      Real.log ((∑ x : E, countingConvolutionPower μ m x ^ 2) /
        (∑ x : E, countingConvolutionPower μ (2 * m) x ^ 2)) := by
  let ξ := countingConvolutionPower μ m
  let A := ∑ x : E, ξ x ^ 2
  let B := ∑ x : E, countingConvolution ξ ξ x ^ 2
  let K := A / B
  have hξ := countingConvolutionPower_nonneg μ hμ m
  have hξmass := sum_countingConvolutionPower μ hmass m
  have hA : 0 < A := probability_squared_norm_pos ξ hξmass
  have hBmass : ∑ x : E, countingConvolution ξ ξ x = 1 := by
    rw [sum_countingConvolution, hξmass, one_mul]
  have hB : 0 < B := probability_squared_norm_pos (countingConvolution ξ ξ) hBmass
  have hK : 1 ≤ K := (counting_doubling_energy_drop ξ hξ hξmass).1
  have hlarge : A / K ≤ B := by
    change A / (A / B) ≤ B
    rw [div_div_cancel₀ hA.ne']
  have hflat := weighted_flattening_absolute_bound ξ hξ hξmass lam b hlam hlam₁ hb
    (convolutionPower_subspace_mass_bound μ hμ hmass lam b hcoset m hm) K hK hlarge
  have hdouble : countingConvolutionPower μ (2 * m) = countingConvolution ξ ξ := by
    rw [two_mul]
    exact countingConvolutionPower_add μ m m
  rw [hdouble]
  change (lam / 120000) * Real.log ((Fintype.card E : ℝ) * A) - (b / 120000 + 1) ≤ Real.log K
  change lam * Real.log ((Fintype.card E : ℝ) * A) ≤ b + 120000 * (1 + Real.log K) at hflat
  linarith only [hflat]

/-- Counting convolution energy decays at every dyadic stage under a
uniform coset-mass bound. The weighted flattening step is proved above;
it is not an additional hypothesis of this theorem. -/
theorem dyadic_convolution_energy_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k : ℕ) :
    Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
      Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam := by
  have ha : 0 < lam / 120000 := by positivity
  have ha₁ : lam / 120000 ≤ 1 := by linarith only [hlam₁]
  have h := dyadic_convolution_energy_of_flattening μ hμ hmass (lam / 120000) (b / 120000 + 1)
    ha ha₁ (by positivity) (convolutionPower_log_flattening μ hμ hmass lam b hlam.le hlam₁ hb hcoset) k
  have harg : -(lam / 120000) * (k : ℝ) = -lam * k / 120000 := by ring
  have herr : (b / 120000 + 1) / (lam / 120000) = (b + 120000) / lam := by field_simp
  simpa only [harg, herr] using h

end BinaryAdjacencyRank
