module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Adding an independent finite random variable preserves a maximal-atom
bound from the first summand. -/
theorem finite_convolution_atom_bound_left {Ω Ξ A : Type*}
    [Fintype Ω] [Fintype Ξ] [AddCommGroup A] [DecidableEq A]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hν : ∀ y, 0 ≤ ν y)
    (hνmass : ∑ y, ν y = 1) (f : Ω → A) (g : Ξ → A) (p : ℝ)
    (hf : ∀ a, (∑ x : Ω, if f x = a then μ x else 0) ≤ p) (a : A) :
    (∑ xy : Ω × Ξ, if f xy.1 + g xy.2 = a then μ xy.1 * ν xy.2 else 0) ≤ p := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ y : Ξ, (∑ x : Ω, if f x = a - g y then μ x else 0) * ν y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [eq_sub_iff_add_eq]
      split_ifs <;> simp
    _ ≤ ∑ y : Ξ, p * ν y := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hf _) (hν y))
    _ = p := by rw [← Finset.mul_sum, hνmass, mul_one]

/-- Either independent summand can supply the atom bound. -/
theorem finite_convolution_atom_bound_right {Ω Ξ A : Type*}
    [Fintype Ω] [Fintype Ξ] [AddCommGroup A] [DecidableEq A]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμmass : ∑ x, μ x = 1) (f : Ω → A) (g : Ξ → A) (p : ℝ)
    (hg : ∀ a, (∑ y : Ξ, if g y = a then ν y else 0) ≤ p) (a : A) :
    (∑ xy : Ω × Ξ, if f xy.1 + g xy.2 = a then μ xy.1 * ν xy.2 else 0) ≤ p := by
  have hh := finite_convolution_atom_bound_left ν μ hμ hμmass g f p hg a
  rw [Fintype.sum_prod_type, Finset.sum_comm] at hh
  rw [Fintype.sum_prod_type]
  simpa only [add_comm, mul_comm] using hh

/-- Independent pairing preserves a terminal linear anti-concentration
bound as soon as one of the two coefficient blocks is unregistered. -/
theorem paired_unregistered_linear_atom_bound {Ω Ξ V W E : Type*}
    [Fintype Ω] [Fintype Ξ] [AddCommGroup E] [DecidableEq E]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (f : Ω → V → E) (g : Ξ → W → E) (K : Set V) (L : Set W) (p : ℝ)
    (hf : ∀ v, v ∉ K → ∀ a, (∑ x, if f x v = a then μ x else 0) ≤ p)
    (hg : ∀ w, w ∉ L → ∀ a, (∑ y, if g y w = a then ν y else 0) ≤ p)
    (v : V) (w : W) (h : v ∉ K ∨ w ∉ L) (a : E) :
    (∑ xy : Ω × Ξ, if f xy.1 v + g xy.2 w = a then μ xy.1 * ν xy.2 else 0) ≤ p := by
  rcases h with hv | hw
  · exact finite_convolution_atom_bound_left μ ν hν hνmass (fun x => f x v) (fun y => g y w) p (hf v hv) a
  · exact finite_convolution_atom_bound_right μ ν hμ hμmass (fun x => f x v) (fun y => g y w) p (hg w hw) a
end BinaryAdjacencyRank
