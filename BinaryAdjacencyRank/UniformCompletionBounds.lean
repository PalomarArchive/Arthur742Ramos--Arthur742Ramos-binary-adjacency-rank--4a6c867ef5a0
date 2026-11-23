module
public import BinaryAdjacencyRank.UniformGapSumMixing
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A physical Fourier gap gives two-sided completion probabilities for
every target in the full row variation space. -/
theorem uniform_sum_completion_probability_bounds {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ)
    (ε : ℝ) (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (v : E) :
    (1-ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) ≤
      ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ) / Fintype.card (∀ i, X i) ∧
    ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ) / Fintype.card (∀ i, X i) ≤
      (1+ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) := by
  have hh := (uniform_sum_mixing_of_gap f ρ hρ hgap v).trans hmix
  rw [mul_div_assoc] at hh
  have hlo := (abs_le.mp hh).1
  have hhi := (abs_le.mp hh).2
  have hc : (0 : ℝ) < Fintype.card (Module.Dual (ZMod 2) E) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (div_le_iff₀ hc).mpr
    nlinarith only [hlo]
  · apply (le_div_iff₀ hc).mpr
    nlinarith only [hhi]
end BinaryAdjacencyRank
