module
public import BinaryAdjacencyRank.ApproximateMeanConcentration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning on a center label makes its incident edges independent.
Outside the specified exceptional center set, approximate half-means give
the degree tail; an actual exposed marginal density transfers it to the
reference configuration with its exact multiplicative cost. -/
theorem conditional_center_degree_tail {I Ω X : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [Fintype X]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (μ : I → Ω → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y) = 1)
    (edge : X → I → Ω → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η C : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hbad : (∑ x : X, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (ν : (X × (I → Ω)) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ xy : X × (I → Ω), if ε+(Fintype.card I : ℝ)*δ ≤
      |(∑ i, edge xy.1 i (xy.2 i))-(Fintype.card I : ℝ)/2| then ν xy else 0) ≤
        C*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  classical
  let E : X → (I → Ω) → Prop := fun x ω => ε+(Fintype.card I : ℝ)*δ ≤
    |(∑ i, edge x i (ω i))-(Fintype.card I : ℝ)/2|
  let T := 2*Real.exp (-ε^2/(4*Fintype.card I))
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hproduct (ω : I → Ω) : 0 ≤ ∏ i, μ i (ω i) := Finset.prod_nonneg (fun i _ => hμ i (ω i))
  have hprodMass : (∑ ω : I → Ω, ∏ i, μ i (ω i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass,Finset.prod_const_one]
  have hpoint (x : X) : (∑ ω : I → Ω, if E x ω then ∏ i, μ i (ω i) else 0) ≤
      (if bad x then 1 else 0)+T := by
    by_cases hx : bad x
    · rw [if_pos hx]
      have hh : (∑ ω : I → Ω, if E x ω then ∏ i, μ i (ω i) else 0) ≤ 1 := by
        apply le_of_le_of_eq _ hprodMass
        apply Finset.sum_le_sum
        intro ω _
        split_ifs
        · exact le_rfl
        · exact hproduct ω
      linarith only [hh,hT]
    · rw [if_neg hx,zero_add]
      have hh := independent_sum_tail_of_approximate_means μ (edge x) hμ hmass (hedge x)
        (fun _ => (1/2 : ℝ)) δ ε hδ hε (hmean x hx)
      simpa only [E,T,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div] using hh
  have hraw : (∑ xy : X × (I → Ω), if E xy.1 xy.2 then μ₀ xy.1*∏ i, μ i (xy.2 i) else 0) ≤ η+T := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x : X, μ₀ x*(∑ ω : I → Ω, if E x ω then ∏ i, μ i (ω i) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        split_ifs <;> simp
      _ ≤ ∑ x : X, μ₀ x*((if bad x then 1 else 0)+T) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ₀ x))
      _ = (∑ x : X, if bad x then μ₀ x else 0)+T := by
        simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib]
        rw [← Finset.sum_mul,hmass₀,one_mul]
      _ ≤ _ := by linarith only [hbad]
  exact (finite_event_mass_of_density_bound (fun xy : X × (I → Ω) => μ₀ xy.1*∏ i, μ i (xy.2 i)) ν C
    hdensity (fun xy => E xy.1 xy.2)).trans (mul_le_mul_of_nonneg_left hraw hC)
end BinaryAdjacencyRank
