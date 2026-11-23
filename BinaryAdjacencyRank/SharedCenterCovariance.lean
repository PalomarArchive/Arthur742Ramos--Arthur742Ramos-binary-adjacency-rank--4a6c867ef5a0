module
public import BinaryAdjacencyRank.ExceptionalMeanBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Two edges conditionally independent at a shared center have small
covariance when both conditional means are near one half off a rare
exceptional center set. The conclusion is the covariance of those means. -/
theorem shared_center_covariance_bound {Ω : Type*} [Fintype Ω]
    (μ p q : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (bad : Ω → Prop) [DecidablePred bad] (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ x else 0) ≤ η)
    (hpmean : ∀ x, ¬bad x → |p x-1/2| ≤ δ)
    (hqmean : ∀ x, ¬bad x → |q x-1/2| ≤ δ) :
    |(∑ x, μ x*p x*q x)-(∑ x, μ x*p x)*(∑ x, μ x*q x)| ≤ 4*(δ+η) := by
  have hpa (x : Ω) : |p x-1/2| ≤ 1 := abs_le.mpr ⟨by linarith only [(hp x).1],by linarith only [(hp x).2]⟩
  have hqa (x : Ω) : |q x-1/2| ≤ 1 := abs_le.mpr ⟨by linarith only [(hq x).1],by linarith only [(hq x).2]⟩
  have hpq (x : Ω) : 0 ≤ p x*q x ∧ p x*q x ≤ 1 :=
    ⟨mul_nonneg (hp x).1 (hq x).1,mul_le_one₀ (hp x).2 (hq x).1 (hq x).2⟩
  have hpqa (x : Ω) : |p x*q x-1/4| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(hpq x).1],by linarith only [(hpq x).2]⟩
  have hgood (x : Ω) (hx : ¬bad x) : |p x*q x-1/4| ≤ 2*δ := by
    have hh := unit_interval_product_deviation (p x) (q x) (1/2) (1/2)
      (by rw [abs_of_nonneg (hq x).1]; exact (hq x).2) (by norm_num)
    norm_num only [show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] at hh
    linarith only [hh,hpmean x hx,hqmean x hx]
  have hpm := finite_mean_error_off_exception μ p hμ hmass bad (1/2) 1 δ η (by norm_num) hδ hpa hpmean hbad
  have hqm := finite_mean_error_off_exception μ q hμ hmass bad (1/2) 1 δ η (by norm_num) hδ hqa hqmean hbad
  have hpqm := finite_mean_error_off_exception μ (fun x => p x*q x) hμ hmass bad (1/4) 1 (2*δ) η
    (by norm_num) (by positivity) hpqa hgood hbad
  have hEq : (∑ x, μ x*q x) ≤ 1 := by
    calc
      _ ≤ ∑ x, μ x := Finset.sum_le_sum (fun x _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq x).2 (hμ x))
      _ = 1 := hmass
  have hEq₀ : 0 ≤ ∑ x, μ x*q x := Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (hq x).1)
  have hproduct := unit_interval_product_deviation (∑ x, μ x*p x) (∑ x, μ x*q x) (1/2) (1/2)
    (by rwa [abs_of_nonneg hEq₀]) (by norm_num)
  norm_num only [show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] at hproduct
  have htriangle := abs_sub_le ((∑ x, μ x*p x*q x)) (1/4) ((∑ x, μ x*p x)*(∑ x, μ x*q x))
  rw [abs_sub_comm (1/4)] at htriangle
  have heq : (∑ x, μ x*(p x*q x)) = ∑ x, μ x*p x*q x := by apply Finset.sum_congr rfl; intro x _; ring
  rw [heq] at hpqm
  linarith only [htriangle,hproduct,hpm,hqm,hpqm,hη]
end BinaryAdjacencyRank
