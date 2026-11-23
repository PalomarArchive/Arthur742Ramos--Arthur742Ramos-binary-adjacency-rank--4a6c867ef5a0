module

public import BinaryAdjacencyRank.ConvolutionPowers

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The physical empirical law has nonnegative weights. -/
theorem physicalBinaryLaw_nonneg {V E : Type*} (f : V → E) (X : Finset V) (x : E) :
    0 ≤ physicalBinaryLaw f X x := by unfold physicalBinaryLaw; positivity

/-- The physical empirical law has total mass one for a nonempty sample. -/
theorem sum_physicalBinaryLaw {V E : Type*} [Fintype E] (f : V → E)
    (X : Finset V) (hX : X.Nonempty) : ∑ x : E, physicalBinaryLaw f X x = 1 := by
  have hcount := Finset.sum_card_fiberwise_eq_card_filter X (Finset.univ : Finset E) f
  simp only [Finset.mem_univ, Finset.filter_true] at hcount
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  simp only [physicalBinaryLaw, ← Finset.sum_div, ← Nat.cast_sum, hcount, div_self hN]

/-- The Fourier transform of the empirical mass function equals the
physical-vertex Fourier average, including all repeated labels. -/
theorem physicalBinaryLaw_fourier {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (f : V → E) (X : Finset V) (L : Module.Dual (ZMod 2) E) :
    (∑ x : E, physicalBinaryLaw f X x * binarySign (L x)) = binaryFourier f X L := by
  have hsum := Finset.sum_fiberwise' X f (fun x => binarySign (L x))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change (∑ x : E, ((X.filter (fun v => f v = x)).card : ℝ) / X.card * binarySign (L x)) =
    (∑ v ∈ X, binarySign (L (f v))) / X.card
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hsum]

/-- The exact even Fourier moment of a physical law is the squared norm
of its convolution power in counting measure. -/
theorem physicalBinaryLaw_even_moment {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (f : V → E) (X : Finset V) (n : ℕ) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X L| ^ (2 * n)) =
      (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
        ∑ x : E, countingConvolutionPower (physicalBinaryLaw f X) n x ^ 2 := by
  rw [countingConvolutionPower_parseval]
  apply Finset.sum_congr rfl
  intro L hL
  rw [physicalBinaryLaw_fourier, pow_mul, pow_mul, sq_abs]

end BinaryAdjacencyRank
