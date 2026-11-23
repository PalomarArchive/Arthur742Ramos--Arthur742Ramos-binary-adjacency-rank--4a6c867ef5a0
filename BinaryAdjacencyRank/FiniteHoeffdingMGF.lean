module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A centered finite law supported in [-1,1] has the Hoeffding MGF
bound. Convexity compares each value with the two endpoints, leaving cosh. -/
theorem finite_centered_bounded_exponential_sum {Ω : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmean : (∑ x, μ x * Z x) = 0) (hbound : ∀ x, |Z x| ≤ 1) (t : ℝ) :
    (∑ x : Ω, μ x * Real.exp (t * Z x)) ≤ Real.exp (t ^ 2 / 2) := by
  have hpoint (x : Ω) : Real.exp (t * Z x) ≤
      ((1 + Z x) / 2) * Real.exp t + ((1 - Z x) / 2) * Real.exp (-t) := by
    have hz := abs_le.mp (hbound x)
    have hα : 0 ≤ (1 + Z x) / 2 := by linarith only [hz.1]
    have hβ : 0 ≤ (1 - Z x) / 2 := by linarith only [hz.2]
    have hh := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) hα hβ
      (by ring : (1 + Z x) / 2 + (1 - Z x) / 2 = (1 : ℝ))
    simp only [smul_eq_mul] at hh
    have heq : ((1 + Z x) / 2) * t + ((1 - Z x) / 2) * (-t) = t * Z x := by ring
    rwa [heq] at hh
  have hsum := Finset.sum_le_sum
    (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => mul_le_mul_of_nonneg_left (hpoint x) (hμ x))
  have heq :
      (∑ x : Ω, μ x * (((1 + Z x) / 2) * Real.exp t + ((1 - Z x) / 2) * Real.exp (-t))) = Real.cosh t := by
    calc
      _ = ∑ x : Ω, (Real.cosh t * μ x +
          ((Real.exp t - Real.exp (-t)) / 2) * (μ x * Z x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Real.cosh_eq]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass, hmean]; ring
  exact (hsum.trans_eq heq).trans (Real.cosh_le_exp_half_sq t)

end BinaryAdjacencyRank
