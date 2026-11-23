module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact product-law exponential moment for independent finite samples. -/
theorem finite_iid_exponential_sum {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (N : ℕ) :
    (∑ ω : Fin N → Ω, (∏ i, μ (ω i)) * Real.exp (∑ i, Y (ω i))) =
      (∑ x : Ω, μ x * Real.exp (Y x)) ^ N := by
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Ω) => μ x * Real.exp (Y x))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Chernoff bound for a physical finite product law, retaining its exact
product weights and allowing positive or negative thresholds. -/
theorem finite_iid_exponential_tail {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (C : ℝ)
    (hmgf : (∑ x : Ω, μ x * Real.exp (Y x)) ≤ C) (N : ℕ) (B : ℝ) :
    (∑ ω : Fin N → Ω, if B ≤ ∑ i, Y (ω i) then ∏ i, μ (ω i) else 0) ≤
      Real.exp (-B) * C ^ N := by
  have hpoint (ω : Fin N → Ω) :
      (if B ≤ ∑ i, Y (ω i) then ∏ i, μ (ω i) else 0) ≤
        Real.exp (-B) * ((∏ i, μ (ω i)) * Real.exp (∑ i, Y (ω i))) := by
    have hprod : 0 ≤ ∏ i, μ (ω i) := Finset.prod_nonneg (fun i _ => hμ (ω i))
    by_cases hB : B ≤ ∑ i, Y (ω i)
    · simp only [hB, ite_true]
      have he : 1 ≤ Real.exp ((∑ i, Y (ω i)) - B) :=
        Real.one_le_exp_iff.mpr (sub_nonneg.mpr hB)
      have hm := mul_le_mul_of_nonneg_left he hprod
      rw [show (∑ i, Y (ω i)) - B = -B + (∑ i, Y (ω i)) by ring, Real.exp_add] at hm
      nlinarith only [hm]
    · simp only [hB, ite_false]
      positivity
  calc
    _ ≤ ∑ ω : Fin N → Ω, Real.exp (-B) * ((∏ i, μ (ω i)) * Real.exp (∑ i, Y (ω i))) :=
      Finset.sum_le_sum (fun ω _ => hpoint ω)
    _ = Real.exp (-B) * (∑ x : Ω, μ x * Real.exp (Y x)) ^ N := by
      rw [← Finset.mul_sum, finite_iid_exponential_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (Real.exp_pos _).le)) hmgf N)
      (Real.exp_pos _).le

/-- A fixed exponential moment gives exponentially small failure for a
linear empirical threshold, with all constants independent of dimension. -/
theorem finite_iid_exponential_linear_tail {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (C : ℝ) (hC : 0 < C)
    (hmgf : (∑ x : Ω, μ x * Real.exp (Y x)) ≤ C) (N : ℕ) :
    (∑ ω : Fin N → Ω, if (Real.log C + 1) * N ≤ ∑ i, Y (ω i)
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ)) := by
  have hh := finite_iid_exponential_tail μ Y hμ C hmgf N ((Real.log C + 1) * N)
  have heq : Real.exp (-((Real.log C + 1) * N)) * C ^ N = Real.exp (-(N : ℝ)) := by
    rw [← Real.exp_log hC, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  exact hh.trans_eq heq

end BinaryAdjacencyRank
