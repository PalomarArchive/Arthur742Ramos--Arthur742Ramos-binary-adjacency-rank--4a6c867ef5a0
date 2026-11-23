module
public import BinaryAdjacencyRank.ConditionalJointSelection
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Both exposed halves can be controlled in one compatible physical
configuration. The full column error is the sum of the two half-errors. -/
theorem exists_conditioned_good_columns_two_blocks {I J L Ω Ξ : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype L] [Fintype Ω] [Fintype Ξ]
    (μ : I → Ω → ℝ) (ν : J → Ξ → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j y, 0 ≤ ν j y)
    (hμmass : ∀ i, (∑ x, μ i x) = 1) (hνmass : ∀ j, (∑ y, ν j y) = 1)
    (X : L → I → Ω → ℝ) (Y : L → J → Ξ → ℝ)
    (hX : ∀ l i x, 0 ≤ X l i x ∧ X l i x ≤ 1)
    (hY : ∀ l j y, 0 ≤ Y l j y ∧ Y l j y ≤ 1)
    (a : L → I → ℝ) (b : L → J → ℝ) (δ ε₁ ε₂ : ℝ)
    (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmean₁ : ∀ l i, |(∑ x, μ i x*X l i x)-a l i| ≤ δ)
    (hmean₂ : ∀ l j, |(∑ y, ν j y*Y l j y)-b l j| ≤ δ)
    (F : (I → Ω) → (J → Ξ) → Prop) [∀ ω, DecidablePred (F ω)]
    (c d ε : ℝ) (hc : 0 < c) (hd : 0 < d) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hright : ∀ ω, (1-ε)*c ≤ (∑ η : J → Ξ, if F ω η then ∏ j, ν j (η j) else 0) ∧
      (∑ η : J → Ξ, if F ω η then ∏ j, ν j (η j) else 0) ≤ (1+ε)*c)
    (hleft : ∀ η, (1-ε)*d ≤ (∑ ω : I → Ω, if F ω η then ∏ i, μ i (ω i) else 0) ∧
      (∑ ω : I → Ω, if F ω η then ∏ i, μ i (ω i) else 0) ≤ (1+ε)*d)
    (hsmall : (1+4*ε)*((Fintype.card L : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card L : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    ∃ ω : I → Ω, ∃ η : J → Ξ,
      F ω η ∧ 0 < (∏ i, μ i (ω i)) ∧ 0 < (∏ j, ν j (η j)) ∧
      ∀ l : L, |((∑ i, X l i (ω i))+(∑ j, Y l j (η j)))-((∑ i, a l i)+(∑ j, b l j))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*δ := by
  classical
  let M := fun ω : I → Ω => ∏ i, μ i (ω i)
  let N := fun η : J → Ξ => ∏ j, ν j (η j)
  let P : (I → Ω) → Prop := fun ω => ∃ l : L,
    ε₁+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X l i (ω i))-(∑ i, a l i)|
  let Q : (J → Ξ) → Prop := fun η => ∃ l : L,
    ε₂+(Fintype.card J : ℝ)*δ ≤ |(∑ j, Y l j (η j))-(∑ j, b l j)|
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  letI : DecidablePred Q := fun _ => Classical.propDecidable _
  have hM (ω : I → Ω) : 0 ≤ M ω := Finset.prod_nonneg (fun i _ => hμ i (ω i))
  have hN (η : J → Ξ) : 0 ≤ N η := Finset.prod_nonneg (fun j _ => hν j (η j))
  have hP := simultaneous_column_tail_of_density μ X hμ hμmass hX a δ ε₁ hδ hε₁ hmean₁
    M hM 1 (by norm_num) (fun _ => (one_mul _).symm.le)
  have hQ := simultaneous_column_tail_of_density ν Y hν hνmass hY b δ ε₂ hδ hε₂ hmean₂
    N hN 1 (by norm_num) (fun _ => (one_mul _).symm.le)
  simp only [mul_one] at hP hQ
  obtain ⟨ω,η,hF,hω,hη,hgood₁,hgood₂⟩ := exists_conditioned_joint_good_pair M N hM hN
    (finite_independent_mass μ hμmass) (finite_independent_mass ν hνmass) F c d ε hc hd hε hεhalf hright hleft
    P Q _ _ hP hQ hsmall
  refine ⟨ω,η,hF,hω,hη,?_⟩
  intro l
  have h₁ : |(∑ i, X l i (ω i))-(∑ i, a l i)| < ε₁+(Fintype.card I : ℝ)*δ :=
    lt_of_not_ge (fun h => hgood₁ ⟨l,h⟩)
  have h₂ : |(∑ j, Y l j (η j))-(∑ j, b l j)| < ε₂+(Fintype.card J : ℝ)*δ :=
    lt_of_not_ge (fun h => hgood₂ ⟨l,h⟩)
  have he : ((∑ i, X l i (ω i))+(∑ j, Y l j (η j)))-((∑ i, a l i)+(∑ j, b l j)) =
      ((∑ i, X l i (ω i))-(∑ i, a l i))+((∑ j, Y l j (η j))-(∑ j, b l j)) := by ring
  rw [he]
  have hh := abs_add_le ((∑ i, X l i (ω i))-(∑ i, a l i)) ((∑ j, Y l j (η j))-(∑ j, b l j))
  linarith only [hh,h₁,h₂]
end BinaryAdjacencyRank
