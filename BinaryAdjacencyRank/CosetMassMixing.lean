module

public import BinaryAdjacencyRank.PhysicalConvolutionMoments
public import BinaryAdjacencyRank.PhysicalSumMixing

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite independent physical-sampling mixing from coset
anticoncentration and a spectral gap. The Fourier moment hypothesis from
the earlier mixing theorem is discharged by weighted BSG/PFR flattening. -/
theorem physical_sum_mixing_of_coset_mass {I J V E : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (X : I ⊕ J → Finset V) (hX : ∀ i, (X i).Nonempty) (f : I ⊕ J → V → E)
    (lam b g : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (k : ℕ) (hcard : Fintype.card I = 2 * 2 ^ k)
    (hcoset : ∀ (i : I) (H : Submodule (ZMod 2) E) (a : E),
      (((X (.inl i)).filter (fun v => f (.inl i) v - a ∈ H)).card : ℝ) / (X (.inl i)).card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |binaryFourier (f (.inr j)) (X (.inr j)) L| ≤ 1 - g) (v : E) :
    |(Fintype.card E : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, {w : V // w ∈ X i}) =>
        ∑ i, f i (x i).val = v)).card : ℝ) /
        (∏ i, ((X i).card : ℝ)) - 1| ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) +
        (b + 120000) / lam - g * Fintype.card J) := by
  apply physical_sum_mixing_of_moments X hX f _ g _ hgap v
  intro i
  rw [hcard]
  exact physical_even_moment_of_coset_mass (f (.inl i)) (X (.inl i)) (hX (.inl i))
    lam b hlam hlam₁ hb (hcoset i) k

end BinaryAdjacencyRank
