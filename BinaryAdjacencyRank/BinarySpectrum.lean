module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.RecenteredSpectrum
public import BinaryAdjacencyRank.DualityLogBounds

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Membership uses the literal normalized Fourier coefficient. -/
theorem mem_binarySpectrum {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (η : ℝ) (L : Module.Dual (ZMod 2) E) :
    L ∈ binarySpectrum f X η ↔ η ≤ |binaryFourier f X L| := by
  simp [binarySpectrum]

/-- The spectrum is nonempty in the unit threshold range, since it contains
the zero character. -/
theorem zero_mem_binarySpectrum {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (η : ℝ) (hη : η ≤ 1) :
    0 ∈ binarySpectrum f X η := by
  rw [mem_binarySpectrum, binaryFourier_zero f X hX, abs_one]
  exact hη

/-- The full literal spectrum satisfies the finite bound under affine mass.
There is no separate nonemptiness or pointwise-spectral assumption. -/
theorem binarySpectrum_card_bound {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ) (hlam : 0 < lam)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ Module.finrank (ZMod 2) E < K ^ t) :
    ((binarySpectrum f X η).card : ℝ) ≤
      Real.exp ((-Real.log (dualityColumnFraction η n K t) / lam) * Real.log 2) /
        dualityRowFraction η n K t := by
  exact small_spectrum_finite_bound f X hX lam hlam hmass (binarySpectrum f X η)
    ⟨0, zero_mem_binarySpectrum f X hX η hη₁⟩ n hdim η hη₀ hη₁
    (fun L hL => (binaryFourier_threshold_iff f X hX L η).mp
      ((mem_binarySpectrum f X η L).mp hL)) K hK t hpower

/-- The full spectrum of the concrete recentered potential-maximizing law
satisfies the finite bound with affine mass fully discharged. -/
theorem binarySpectrum_card_bound_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 < lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (n : ℕ) (hdim : labelAffineDimension f X ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ labelAffineDimension f X < K ^ t) :
    ((binarySpectrum (recenteredLabels f X a ha) X η).card : ℝ) ≤
      Real.exp ((-Real.log (dualityColumnFraction η n K t) / lam) * Real.log 2) /
        dualityRowFraction η n K t := by
  exact binarySpectrum_card_bound (recenteredLabels f X a ha) X hX lam hlam
    (fun Q j hj => affine_mass_recentered f lam hlam.le X hX hmax a ha Q j hj)
    n hdim η hη₀ hη₁ K hK t hpower

end BinaryAdjacencyRank
