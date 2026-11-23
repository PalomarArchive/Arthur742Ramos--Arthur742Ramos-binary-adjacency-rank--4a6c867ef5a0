module

public import BinaryAdjacencyRank.CountingFourier
public import BinaryAdjacencyRank.FourierHolder

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite quantitative mixing for independent uniform samples, with a
Fourier moment bound on the first block and a nontrivial-character gap on
the remaining block. The probabilities are literal finite tuple counts.
The moment bound is an input, not a flattening conclusion. -/
theorem uniform_sum_mixing_of_moments {I J E : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {A : I ⊕ J → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (E₀ g : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : A (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (A (.inl i))| ^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : A (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (A (.inr j))| ≤
        Real.exp (-g)) (v : E) :
    |(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card : ℝ) /
        Fintype.card (∀ i, A i) - 1| ≤ Real.exp (E₀ - g * Fintype.card J) := by
  let c := fun (i : I ⊕ J) (L : Module.Dual (ZMod 2) E) =>
    (∑ x : A i, binarySign (L (f i x))) / (Fintype.card (A i) : ℝ)
  have hc₀ (i : I ⊕ J) : c i 0 = 1 := by
    have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [c, binarySign, hcard]
  have hbound := fourier_product_remainder_bound
    (fun i L => c (.inl i) L) (fun j L => c (.inr j) L) (fun L => binarySign (L v))
    (Real.exp E₀) (Real.exp (-g)) (Real.exp_pos _).le
    (fun L => (binarySign_abs _).le) (by simp [binarySign])
    (fun i => hc₀ (.inl i)) (fun j => hc₀ (.inr j)) hmoment hgap
  have hexp : Real.exp E₀ * Real.exp (-g) ^ Fintype.card J =
      Real.exp (E₀ - g * Fintype.card J) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hbound
  rw [uniform_sum_fourier_inversion f v]
  simpa only [Fintype.prod_sum_type, c, mul_assoc] using hbound

end BinaryAdjacencyRank
