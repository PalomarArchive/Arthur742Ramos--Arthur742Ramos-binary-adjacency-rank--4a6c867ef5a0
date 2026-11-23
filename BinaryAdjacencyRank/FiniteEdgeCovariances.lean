module
public import BinaryAdjacencyRank.SharedCenterCovariance
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite probability average retains the unit interval. -/
theorem finite_unit_interval_mean_bounds {A : Type*} [Fintype A] (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hmass : ∑ a, μ a = 1) (F : A → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    0 ≤ (∑ a, μ a*F a) ∧ (∑ a, μ a*F a) ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (hμ a) (hF a).1),?_⟩
  calc
    _ ≤ ∑ a, μ a := Finset.sum_le_sum (fun a _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF a).2 (hμ a))
    _ = 1 := hmass


/-- Exact factorization of expectations for observations on two independent
finite blocks; each block may itself contain several physical positions. -/
theorem finite_product_observation_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1*g xy.2) =
      (∑ x, μ x*f x)*(∑ y, ν y*g y) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by ring)

/-- Two actual edge observations sharing one independently sampled center
have exponentially small covariance from their off-exception half-means. -/
theorem independent_shared_edge_covariance_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (μ₂ : Z → ℝ)
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y) (hμ₂ : ∀ z, 0 ≤ μ₂ z)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1) (hmass₂ : ∑ z, μ₂ z = 1)
    (f : X → Y → ℝ) (g : X → Z → ℝ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) (hg : ∀ x z, 0 ≤ g x z ∧ g x z ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hfmean : ∀ x, ¬bad x → |(∑ y, μ₁ y*f x y)-1/2| ≤ δ)
    (hgmean : ∀ x, ¬bad x → |(∑ z, μ₂ z*g x z)-1/2| ≤ δ) :
    |(∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*f xyz.1 xyz.2.1*g xyz.1 xyz.2.2)-
      (∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*f xyz.1 xyz.2.1)*
      (∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*g xyz.1 xyz.2.2)| ≤ 4*(δ+η) := by
  have hjoint (F : X → Y → ℝ) (G : X → Z → ℝ) :
      (∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*F xyz.1 xyz.2.1*G xyz.1 xyz.2.2) =
        ∑ x, μ₀ x*(∑ y, μ₁ y*F x y)*(∑ z, μ₂ z*G x z) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc,← finite_product_observation_factorization μ₁ μ₂ (F x) (G x),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun yz _ => by ring)
  have hleft := hjoint f (fun _ _ => 1)
  have hright := hjoint (fun _ _ => 1) g
  simp only [mul_one,hmass₂] at hleft
  simp only [mul_one,hmass₁,one_mul] at hright
  rw [hjoint f g,hleft,hright]
  exact shared_center_covariance_bound μ₀ (fun x => ∑ y, μ₁ y*f x y) (fun x => ∑ z, μ₂ z*g x z)
    hμ₀ hmass₀ (fun x => finite_unit_interval_mean_bounds μ₁ hμ₁ hmass₁ (f x) (hf x))
    (fun x => finite_unit_interval_mean_bounds μ₂ hμ₂ hmass₂ (g x) (hg x)) bad δ η hδ hη hbad hfmean hgmean

/-- Observations on disjoint independent physical blocks have exactly
zero covariance, with both full-product marginal means retained. -/
theorem independent_disjoint_block_covariance_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∑ x, μ x = 1) (hν : ∑ y, ν y = 1)
    (f : X → ℝ) (g : Y → ℝ) :
    (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1*g xy.2)-
      (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1)*(∑ xy : X × Y, μ xy.1*ν xy.2*g xy.2) = 0 := by
  have hleft := finite_product_observation_factorization μ ν f (fun _ => 1)
  have hright := finite_product_observation_factorization μ ν (fun _ => 1) g
  simp only [mul_one,hν] at hleft
  simp only [mul_one,hμ,one_mul] at hright
  rw [finite_product_observation_factorization,hleft,hright]
  ring
end BinaryAdjacencyRank
