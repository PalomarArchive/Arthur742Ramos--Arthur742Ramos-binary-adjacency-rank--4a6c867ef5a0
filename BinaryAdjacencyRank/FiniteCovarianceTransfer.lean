module
public import BinaryAdjacencyRank.ExceptionalMeanBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Relative pointwise density error transfers every bounded observable's
expectation with the same absolute error. -/
theorem finite_expectation_difference_of_density {Ω : Type*} [Fintype Ω]
    (μ ν f : Ω → ℝ) (hmass : ∑ x, μ x = 1) (ρ : ℝ)
    (hdensity : ∀ x, |ν x-μ x| ≤ ρ*μ x) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x, ν x*f x)-(∑ x, μ x*f x)| ≤ ρ := by
  have heq : (∑ x, ν x*f x)-(∑ x, μ x*f x) = ∑ x, (ν x-μ x)*f x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [heq]
  calc
    _ ≤ ∑ x, |(ν x-μ x)*f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ρ*μ x := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hdensity x)
    _ = ρ := by rw [← Finset.mul_sum,hmass,mul_one]

/-- Comparing at most four exposed positions changes a covariance of
unit-interval observations by at most three density errors. -/
theorem finite_covariance_bound_of_density {Ω : Type*} [Fintype Ω]
    (μ ν f g : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hmass : ∑ x, μ x = 1) (hνmass : ∑ x, ν x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (ρ κ : ℝ) (hdensity : ∀ x, |ν x-μ x| ≤ ρ*μ x)
    (hcov : |(∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x)| ≤ κ) :
    |(∑ x, ν x*f x*g x)-(∑ x, ν x*f x)*(∑ x, ν x*g x)| ≤ κ+3*ρ := by
  have hfa (x : Ω) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  have hga (x : Ω) : |g x| ≤ 1 := by rw [abs_of_nonneg (hg x).1]; exact (hg x).2
  have hfga (x : Ω) : |f x*g x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hfa x) (hga x) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hdf := finite_expectation_difference_of_density μ ν f hmass ρ hdensity hfa
  have hdg := finite_expectation_difference_of_density μ ν g hmass ρ hdensity hga
  have hdfg := finite_expectation_difference_of_density μ ν (fun x => f x*g x) hmass ρ hdensity hfga
  have hmean (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1)
      (a : Ω → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) : |∑ x, w x*a x| ≤ 1 := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (ha x).1))]
    calc
      _ ≤ ∑ x, w x := Finset.sum_le_sum (fun x _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha x).2 (hw x))
      _ = 1 := hm
  have hprod := unit_interval_product_deviation (∑ x, ν x*f x) (∑ x, ν x*g x)
    (∑ x, μ x*f x) (∑ x, μ x*g x) (hmean ν hν hνmass g hg) (hmean μ hμ hmass f hf)
  have hfg : ∀ w : Ω → ℝ, (∑ x, w x*(f x*g x)) = ∑ x, w x*f x*g x := by
    intro w
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hfg,hfg] at hdfg
  have heq : (∑ x, ν x*f x*g x)-(∑ x, ν x*f x)*(∑ x, ν x*g x) =
      ((∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x))+
        (((∑ x, ν x*f x*g x)-(∑ x, μ x*f x*g x))-
          ((∑ x, ν x*f x)*(∑ x, ν x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x))) := by ring
  rw [heq]
  have ht := abs_add_le ((∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x))
    (((∑ x, ν x*f x*g x)-(∑ x, μ x*f x*g x))-
      ((∑ x, ν x*f x)*(∑ x, ν x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x)))
  have hs := abs_sub ((∑ x, ν x*f x*g x)-(∑ x, μ x*f x*g x))
    ((∑ x, ν x*f x)*(∑ x, ν x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x))
  linarith only [ht,hs,hcov,hprod,hdf,hdg,hdfg]
end BinaryAdjacencyRank
