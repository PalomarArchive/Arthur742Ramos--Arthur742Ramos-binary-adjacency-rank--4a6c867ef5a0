module
public import BinaryAdjacencyRank.FiniteEdgeCovariances
public import BinaryAdjacencyRank.FiniteCovarianceTransfer
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual exposed reference law preserves the shared-center edge
covariance bound up to three relative-density errors. -/
theorem reference_shared_edge_covariance_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (μ₂ : Z → ℝ)
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y) (hμ₂ : ∀ z, 0 ≤ μ₂ z)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1) (hmass₂ : ∑ z, μ₂ z = 1)
    (f : X → Y → ℝ) (g : X → Z → ℝ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) (hg : ∀ x z, 0 ≤ g x z ∧ g x z ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ η ρ : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hfmean : ∀ x, ¬bad x → |(∑ y, μ₁ y*f x y)-1/2| ≤ δ)
    (hgmean : ∀ x, ¬bad x → |(∑ z, μ₂ z*g x z)-1/2| ≤ δ)
    (ν : X × (Y × Z) → ℝ) (hν : ∀ xyz, 0 ≤ ν xyz) (hνmass : ∑ xyz, ν xyz = 1)
    (hdensity : ∀ xyz, |ν xyz-μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2| ≤
      ρ*(μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2)) :
    |(∑ xyz, ν xyz*f xyz.1 xyz.2.1*g xyz.1 xyz.2.2)-
      (∑ xyz, ν xyz*f xyz.1 xyz.2.1)*(∑ xyz, ν xyz*g xyz.1 xyz.2.2)| ≤ 4*(δ+η)+3*ρ := by
  let μ : X × (Y × Z) → ℝ := fun xyz => μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2
  have hμ (xyz : X × (Y × Z)) : 0 ≤ μ xyz := mul_nonneg (mul_nonneg (hμ₀ _) (hμ₁ _)) (hμ₂ _)
  have hmass : ∑ xyz, μ xyz = 1 := by
    simp only [μ,Fintype.sum_prod_type,← Finset.mul_sum,hmass₂,hmass₁,hmass₀,mul_one]
  have hcov := independent_shared_edge_covariance_bound μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hmass₀ hmass₁ hmass₂
    f g hf hg bad δ η hδ hη hbad hfmean hgmean
  exact finite_covariance_bound_of_density μ ν (fun xyz => f xyz.1 xyz.2.1) (fun xyz => g xyz.1 xyz.2.2)
    hμ hν hmass hνmass (fun xyz => hf _ _) (fun xyz => hg _ _) ρ (4*(δ+η)) hdensity hcov

/-- Observations on disjoint physical blocks have reference covariance
at most three relative-density errors from their independent product law. -/
theorem reference_disjoint_edge_covariance_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (ν : X × Y → ℝ) (hν : ∀ xy, 0 ≤ ν xy) (hνmass : ∑ xy, ν xy = 1)
    (ρ : ℝ) (hdensity : ∀ xy, |ν xy-μ₀ xy.1*μ₁ xy.2| ≤ ρ*(μ₀ xy.1*μ₁ xy.2)) :
    |(∑ xy, ν xy*f xy.1*g xy.2)-(∑ xy, ν xy*f xy.1)*(∑ xy, ν xy*g xy.2)| ≤ 3*ρ := by
  let μ : X × Y → ℝ := fun xy => μ₀ xy.1*μ₁ xy.2
  have hmass : ∑ xy, μ xy = 1 := by
    simp only [μ,Fintype.sum_prod_type,← Finset.mul_sum,hmass₁,mul_one,hmass₀]
  have hcov : |(∑ xy, μ xy*f xy.1*g xy.2)-(∑ xy, μ xy*f xy.1)*(∑ xy, μ xy*g xy.2)| ≤ 0 := by
    rw [independent_disjoint_block_covariance_zero μ₀ μ₁ hmass₀ hmass₁ f g,abs_zero]
  simpa only [zero_add] using finite_covariance_bound_of_density μ ν (fun xy => f xy.1) (fun xy => g xy.2)
    (fun xy => mul_nonneg (hμ₀ _) (hμ₁ _)) hν hmass hνmass (fun xy => hf _) (fun xy => hg _) ρ 0 hdensity hcov
end BinaryAdjacencyRank
