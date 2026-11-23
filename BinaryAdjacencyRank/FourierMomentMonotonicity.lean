module

public import BinaryAdjacencyRank.PhysicalConvolutionMoments
public import BinaryAdjacencyRank.BankFourierTransfer

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Absolute moments decrease with the exponent for coefficients in [-1,1]. -/
theorem abs_moment_antitone {K : Type*} [Fintype K] (a : K → ℝ)
    (ha : ∀ k, |a k| ≤ 1) (p q : ℕ) (hpq : p ≤ q) :
    (∑ k : K, |a k| ^ q) ≤ ∑ k : K, |a k| ^ p := by
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_of_le_one (abs_nonneg _) (ha k) hpq)

/-- Frequency translation preserves the counting absolute moment. -/
theorem abs_moment_add_shift {K : Type*} [AddGroup K] [Fintype K]
    (a : K → ℝ) (t : K) (p : ℕ) :
    (∑ k : K, |a (k + t)| ^ p) = ∑ k : K, |a k| ^ p :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

/-- The same physical Fourier-moment bound applies to every frequency
shift and every larger moment exponent, as used in Lemma 5's Holder step. -/
theorem physical_shifted_higher_moment {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      ((X.filter (fun v => f v - a ∈ H)).card : ℝ) / X.card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k p : ℕ) (hp : 2 * 2 ^ k ≤ p) (t : Module.Dual (ZMod 2) E) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X (L + t)| ^ p) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam) := by
  rw [abs_moment_add_shift]
  exact (abs_moment_antitone (binaryFourier f X) (binaryFourier_abs_le_one f X hX) _ _ hp).trans
    (physical_even_moment_of_coset_mass f X hX lam b hlam hlam₁ hb hcoset k)

end BinaryAdjacencyRank
