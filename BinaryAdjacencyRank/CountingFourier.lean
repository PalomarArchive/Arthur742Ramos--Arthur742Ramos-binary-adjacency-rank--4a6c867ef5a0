module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Orthogonality on the finite dual, with counting normalization. -/
theorem sum_binarySign_dual {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] (x : E) :
    ∑ L : Module.Dual (ZMod 2) E, binarySign (L x) =
      if x = 0 then (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) else 0 := by
  simpa only [Module.Dual.eval_apply, Module.eval_apply_eq_zero_iff] using
    sum_binarySign_linear (Module.Dual.eval (ZMod 2) E x)

/-- Fourier inversion for a real weight on a finite binary vector space.
No probability or normalization assumption is needed. -/
theorem counting_fourier_inversion {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (μ : E → ℝ) (x : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * μ x =
      ∑ L : Module.Dual (ZMod 2) E, (∑ y : E, μ y * binarySign (L y)) * binarySign (L x) := by
  calc
    _ = ∑ y : E, μ y * (if y = x then (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) else 0) := by
      simp [mul_comm]
    _ = ∑ y : E, μ y * ∑ L : Module.Dual (ZMod 2) E, binarySign (L (y - x)) := by
      simp only [sum_binarySign_dual, sub_eq_zero]
    _ = _ := by
      simp only [ZModModule.sub_eq_add, map_add, binarySign_add, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L hL
      apply Finset.sum_congr rfl
      intro y hy
      ring

/-- Parseval for arbitrary real weights, in the manuscript's counting
normalization. The cardinal factor is written on the dual to avoid a
hidden cardinality equivalence. -/
theorem counting_fourier_parseval {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (μ : E → ℝ) :
    (∑ L : Module.Dual (ZMod 2) E, (∑ x : E, μ x * binarySign (L x)) ^ 2) =
      (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * ∑ x : E, μ x ^ 2 := by
  calc
    _ = ∑ x : E, ∑ y : E, μ x * μ y *
        ∑ L : Module.Dual (ZMod 2) E, binarySign (L (x - y)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum,
        ZModModule.sub_eq_add, map_add, binarySign_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro L hL
      ring
    _ = _ := by
      simp only [sum_binarySign_dual, sub_eq_zero, mul_ite, mul_zero]
      simp [pow_two, Finset.mul_sum, mul_comm, mul_assoc]

/-- Binary characters send finite sums of bits to products. -/
theorem binarySign_sum {I : Type*} (s : Finset I) (f : I → ZMod 2) :
    binarySign (∑ i ∈ s, f i) = ∏ i ∈ s, binarySign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [binarySign]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, binarySign_add, ih]

/-- The Fourier transform of a sum of independent uniform finite samples
is the product of the physical Fourier averages. -/
theorem binarySign_sum_samples {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E]
    [Module (ZMod 2) E] {A : I → Type*} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → E) (L : Module.Dual (ZMod 2) E) :
    (∑ x : (∀ i, A i), binarySign (L (∑ i, f i (x i)))) =
      ∏ i, ∑ x : A i, binarySign (L (f i x)) := by
  simp only [map_sum, binarySign_sum]
  exact (Fintype.prod_sum (fun i x => binarySign (L (f i x)))).symm

/-- Counting-character inversion for the sum of independent finite samples,
with its exact probability denominator. Empty sample spaces are excluded. -/
theorem uniform_sum_fourier_inversion {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (v : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card : ℝ) /
        Fintype.card (∀ i, A i) =
      ∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign (L (f i x))) / Fintype.card (A i)) := by
  have hraw : (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card : ℝ) =
      ∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ∑ x : A i, binarySign (L (f i x)) := by
    calc
      _ = ∑ x : (∀ i, A i), (if (∑ i, f i (x i)) = v then
          (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) else 0) := by
        simp [Finset.sum_ite, mul_comm]
      _ = ∑ x : (∀ i, A i), ∑ L : Module.Dual (ZMod 2) E,
          binarySign (L ((∑ i, f i (x i)) - v)) := by
        simp only [sum_binarySign_dual, sub_eq_zero]
      _ = _ := by
        simp only [ZModModule.sub_eq_add, map_add, binarySign_add]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro L hL
        rw [← Finset.sum_mul, binarySign_sum_samples]
        ring
  rw [hraw, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  simp [Fintype.card_pi, Nat.cast_prod]

/-- A finite binary vector space and its linear dual have equal cardinality. -/
theorem binary_dual_card {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)] :
    Fintype.card (Module.Dual (ZMod 2) E) = Fintype.card E := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) E),
    Subspace.dual_finrank_eq]

/-- The counting binary Fourier transform determines every real weight. -/
theorem counting_fourier_injective {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (μ ν : E → ℝ)
    (h : ∀ L : Module.Dual (ZMod 2) E,
      (∑ x : E, μ x * binarySign (L x)) = ∑ x : E, ν x * binarySign (L x)) : μ = ν := by
  funext x
  have hcard : (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  rw [counting_fourier_inversion μ x, counting_fourier_inversion ν x]
  simp only [h]

end BinaryAdjacencyRank
