module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A deterministic degree target subtracts from a normalized finite
expectation with its full value. -/
theorem finite_expectation_const_sub {C : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : C → ℝ) (d : ℝ) :
    (∑ c, μ c*(d-Y c))=d-∑ c, μ c*Y c := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul]

/-- A group's total expected degree defect is bounded by the sum of
its individual expected degree errors. -/
theorem finite_sum_defect_mean_bound {C I : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : I → C → ℝ) (d : I → ℝ)
    (S : Finset I) (B : ℝ) (hmean : ∀ i ∈ S, |(∑ c, μ c*Y i c)-d i| ≤ B) :
    |(∑ c, μ c*(∑ i ∈ S, (d i-Y i c)))| ≤ (S.card:ℝ)*B := by
  have he : (∑ c, μ c*(∑ i ∈ S, (d i-Y i c)))=
      ∑ i ∈ S, (d i-∑ c, μ c*Y i c) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact finite_expectation_const_sub μ hmass (Y i) (d i)
  rw [he]
  calc
    _ ≤ ∑ i ∈ S, |d i-∑ c, μ c*Y i c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum (fun i hi => by rw [abs_sub_comm]; exact hmean i hi)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

/-- Reversing a graph-degree total and adding a deterministic calibration
preserves its centered second moment. -/
theorem finite_variance_const_sub {C : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : C → ℝ) (d : ℝ) :
    (∑ c, μ c*((d-Y c)-(∑ x, μ x*(d-Y x)))^2)=
      ∑ c, μ c*(Y c-(∑ x, μ x*Y x))^2 := by
  rw [finite_expectation_const_sub μ hmass Y d]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  ring
end BinaryAdjacencyRank
