module

public import BinaryAdjacencyRank.RecenteredMass
public import BinaryAdjacencyRank.SpectrumBound

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The two concrete character conventions agree with counting normalization. -/
theorem binaryFourier_eq_binarySign_sum {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (L : Module.Dual (ZMod 2) E) :
    binaryFourier f X L = (∑ v ∈ X, binarySign (L (f v))) / X.card := rfl

/-- Convert a normalized Fourier threshold to the counting inequality used in
approximate duality, without losing the physical multiplicity of any label. -/
theorem binaryFourier_threshold_iff {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (L : Module.Dual (ZMod 2) E) (η : ℝ) :
    η ≤ |binaryFourier f X L| ↔ η * X.card ≤ |∑ v ∈ X, binarySign (L (f v))| := by
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  rw [binaryFourier_eq_binarySign_sum, abs_div, abs_of_pos hXpos, le_div_iff₀ hXpos]

/-- Finite small-spectrum estimate for the actual recentered Fourier law of
a potential maximizer. All hypotheses about affine mass are discharged using
the maximizing property; only the explicit numerical parameters remain. -/
theorem small_spectrum_bound_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 < lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (A : Finset (Module.Dual (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction))
    (hA : A.Nonempty) (n : ℕ) (hdim : labelAffineDimension f X ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hspec : ∀ L ∈ A, η ≤ |binaryFourier (recenteredLabels f X a ha) X L|)
    (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ labelAffineDimension f X < K ^ t) :
    let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
    let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
    let p := (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
      ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)
    let q := (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)
    (A.card : ℝ) ≤ Real.exp ((-Real.log q / lam) * Real.log 2) / (p / 2) := by
  apply small_spectrum_finite_bound (recenteredLabels f X a ha) X hX lam hlam
    (fun Q j hj => affine_mass_recentered f lam hlam.le X hX hmax a ha Q j hj)
    A hA n hdim η hη₀ hη₁
    (fun L hL => (binaryFourier_threshold_iff _ X hX L η).mp (hspec L hL))
    K hK t hpower

end BinaryAdjacencyRank
