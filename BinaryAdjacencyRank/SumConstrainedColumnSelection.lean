module
public import BinaryAdjacencyRank.ConditionedColumnSelection
public import BinaryAdjacencyRank.WeightedGapSumMixing
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent rows with intrinsic Fourier gaps and controlled coordinate
means have one positive-mass prescribed-sum configuration with all column
loads concentrated. Both half-block completion estimates are proved here. -/
theorem exists_sum_constrained_good_columns {I J L Ω Ξ E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype L] [Fintype Ω] [Fintype Ξ]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : I → Ω → ℝ) (ν : J → Ξ → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j y, 0 ≤ ν j y)
    (hμmass : ∀ i, (∑ x, μ i x) = 1) (hνmass : ∀ j, (∑ y, ν j y) = 1)
    (f : I → Ω → E) (g : J → Ξ → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap₁ : ∀ i T, T ≠ (0 : Module.Dual (ZMod 2) E) → |∑ x, μ i x*binarySign (T (f i x))| ≤ ρ)
    (hgap₂ : ∀ j T, T ≠ (0 : Module.Dual (ZMod 2) E) → |∑ y, ν j y*binarySign (T (g j y))| ≤ ρ)
    (X : L → I → Ω → ℝ) (Y : L → J → Ξ → ℝ)
    (hX : ∀ l i x, 0 ≤ X l i x ∧ X l i x ≤ 1)
    (hY : ∀ l j y, 0 ≤ Y l j y ∧ Y l j y ≤ 1)
    (a : L → I → ℝ) (b : L → J → ℝ) (δ ε₁ ε₂ ε : ℝ)
    (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmean₁ : ∀ l i, |(∑ x, μ i x*X l i x)-a l i| ≤ δ)
    (hmean₂ : ∀ l j, |(∑ y, ν j y*Y l j y)-b l j| ≤ δ)
    (hmix₁ : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (hmix₂ : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card L : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card L : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) (v : E) :
    ∃ ω : I → Ω, ∃ η : J → Ξ,
      (∑ i, f i (ω i))+(∑ j, g j (η j)) = v ∧
      0 < (∏ i, μ i (ω i)) ∧ 0 < (∏ j, ν j (η j)) ∧
      ∀ l : L, |((∑ i, X l i (ω i))+(∑ j, Y l j (η j)))-((∑ i, a l i)+(∑ j, b l j))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*δ := by
  classical
  let F : (I → Ω) → (J → Ξ) → Prop := fun ω η =>
    (∑ i, f i (ω i))+(∑ j, g j (η j)) = v
  let c : ℝ := 1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hright (ω : I → Ω) :
      (1-ε)*c ≤ (∑ η : J → Ξ, if F ω η then ∏ j, ν j (η j) else 0) ∧
      (∑ η : J → Ξ, if F ω η then ∏ j, ν j (η j) else 0) ≤ (1+ε)*c := by
    have hh := weighted_sum_completion_probability_bounds ν hνmass g ρ hρ hgap₂ ε hmix₂
      (v-(∑ i, f i (ω i)))
    have hi (η : J → Ξ) : F ω η ↔ (∑ j, g j (η j)) = v-(∑ i, f i (ω i)) := by
      dsimp only [F]
      rw [eq_sub_iff_add_eq]
      simp only [add_comm]
    simpa only [hi,c,div_eq_mul_inv,one_mul] using hh
  have hleft (η : J → Ξ) :
      (1-ε)*c ≤ (∑ ω : I → Ω, if F ω η then ∏ i, μ i (ω i) else 0) ∧
      (∑ ω : I → Ω, if F ω η then ∏ i, μ i (ω i) else 0) ≤ (1+ε)*c := by
    have hh := weighted_sum_completion_probability_bounds μ hμmass f ρ hρ hgap₁ ε hmix₁
      (v-(∑ j, g j (η j)))
    have hi (ω : I → Ω) : F ω η ↔ (∑ i, f i (ω i)) = v-(∑ j, g j (η j)) := by
      dsimp only [F]
      rw [eq_sub_iff_add_eq]
    simpa only [hi,c,div_eq_mul_inv,one_mul] using hh
  exact exists_conditioned_good_columns_two_blocks μ ν hμ hν hμmass hνmass X Y hX hY a b δ ε₁ ε₂
    hδ hε₁ hε₂ hmean₁ hmean₂ F c c ε hc hc hε hεhalf hright hleft hsmall
end BinaryAdjacencyRank
