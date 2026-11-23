module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Bounded observations with approximate means outside an exceptional
set have an explicit unconditional mean error. -/
theorem finite_mean_error_off_exception {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (bad : Ω → Prop) [DecidablePred bad] (a B δ η : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hglobal : ∀ x, |f x-a| ≤ B) (hgood : ∀ x, ¬bad x → |f x-a| ≤ δ)
    (hbad : (∑ x, if bad x then μ x else 0) ≤ η) :
    |(∑ x, μ x*f x)-a| ≤ δ+B*η := by
  have heq : (∑ x, μ x*f x)-a = ∑ x, μ x*(f x-a) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul]
  rw [heq]
  calc
    _ ≤ ∑ x, |μ x*(f x-a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, μ x*|f x-a| := by simp only [abs_mul,abs_of_nonneg (hμ _)]
    _ ≤ ∑ x, μ x*(δ+(if bad x then B else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hμ x)
      by_cases hx : bad x
      · rw [if_pos hx]
        linarith only [hglobal x,hδ]
      · rw [if_neg hx,add_zero]
        exact hgood x hx
    _ = δ+B*(∑ x, if bad x then μ x else 0) := by
      simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,hmass,one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : bad x <;> simp only [hx,ite_true,ite_false,mul_zero] <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hbad hB
      linarith only [hh]

/-- Products of numbers in the unit interval change by at most the sum
of their coordinate changes. -/
theorem unit_interval_product_deviation (p q a b : ℝ)
    (hq : |q| ≤ 1) (ha : |a| ≤ 1) :
    |p*q-a*b| ≤ |p-a|+|q-b| := by
  rw [show p*q-a*b = (p-a)*q+a*(q-b) by ring]
  calc
    _ ≤ |(p-a)*q|+|a*(q-b)| := abs_add_le _ _
    _ = |p-a| * |q|+|a| * |q-b| := by rw [abs_mul,abs_mul]
    _ ≤ |p-a| * 1+1*|q-b| := add_le_add
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ = _ := by ring
end BinaryAdjacencyRank
