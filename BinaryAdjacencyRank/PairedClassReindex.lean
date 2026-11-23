module
public import BinaryAdjacencyRank.PairedPacketReindex
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Reindexing a physical pair class preserves its unnormalized mass. -/
theorem reindexed_pair_class_mass {Ω Ξ : Type*} [DecidableEq Ω] [DecidableEq Ξ]
    (e : Ω × Ω ≃ Ξ) (T : Finset Ω) (μ : Ω → ℝ) (w : Ξ → ℝ)
    (hw : ∀ x y, w (e (x,y)) = μ x*μ y) :
    (∑ z ∈ (T.product T).image e, w z) = (∑ x ∈ T, μ x)^2 := by
  rw [Finset.sum_image]
  · simpa only [hw] using finite_class_pair_mass T μ
  · exact fun _ _ _ _ h => e.injective h

/-- The conditional doubled-packet law is the product of the two original
terminal laws, pointwise under the physical packet equivalence. -/
theorem reindexed_pair_class_law {Ω Ξ : Type*} [DecidableEq Ω] [DecidableEq Ξ]
    (e : Ω × Ω ≃ Ξ) (T : Finset Ω) (μ : Ω → ℝ) (w : Ξ → ℝ)
    (hw : ∀ x y, w (e (x,y)) = μ x*μ y) (x y : Ω) :
    (if e (x,y) ∈ (T.product T).image e then
      w (e (x,y))/(∑ z ∈ (T.product T).image e, w z) else 0) =
      (if x ∈ T then μ x/(∑ z ∈ T, μ z) else 0)*
      (if y ∈ T then μ y/(∑ z ∈ T, μ z) else 0) := by
  rw [reindexed_pair_class_mass e T μ w hw,hw]
  have hm : e (x,y) ∈ (T.product T).image e ↔ (x,y) ∈ T.product T := by
    simp only [Finset.mem_image,e.injective.eq_iff,exists_eq_right]
  simp only [hm]
  symm
  rw [normalized_class_pair_law,finite_class_pair_mass]

/-- The actual doubled class pays precisely twice the logarithmic
single-class conditioning cost. -/
theorem reindexed_pair_class_exponential_mass {Ω Ξ : Type*} [DecidableEq Ω] [DecidableEq Ξ]
    (e : Ω × Ω ≃ Ξ) (T : Finset Ω) (μ : Ω → ℝ) (w : Ξ → ℝ)
    (hw : ∀ x y, w (e (x,y)) = μ x*μ y) (H : ℝ)
    (hT : Real.exp (-H) ≤ ∑ x ∈ T, μ x) :
    Real.exp (-2*H) ≤ ∑ z ∈ (T.product T).image e, w z := by
  rw [reindexed_pair_class_mass e T μ w hw,← finite_class_pair_mass T μ]
  exact finite_pair_class_exponential_mass T μ H hT
end BinaryAdjacencyRank
