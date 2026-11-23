module
public import BinaryAdjacencyRank.ConditionalProductMarginal
public import BinaryAdjacencyRank.WeightedGapSumMixing
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent weighted completion rows give the actual normalized
conditional exposed-block law and its two-sided density comparison. -/
theorem weighted_completion_conditioned_marginal {A I Ω E : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ν : I → Ω → ℝ) (hν : ∀ i y, 0 ≤ ν i y) (hνmass : ∀ i, (∑ y, ν i y) = 1)
    (f : I → Ω → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) → |∑ y, ν i y * binarySign (L (f i y))| ≤ ρ)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (target : A → E) :
    let Z := ∑ xy : A × (I → Ω), if (∑ i, f i (xy.2 i)) = target xy.1
      then μ xy.1 * (∏ i, ν i (xy.2 i)) else 0
    let marginal := fun x : A =>
      (∑ y : I → Ω, if (∑ i, f i (y i)) = target x then μ x*(∏ i, ν i (y i)) else 0)/Z
    0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧
      ∀ x, (1-4*ε)*μ x ≤ marginal x ∧ marginal x ≤ (1+4*ε)*μ x := by
  classical
  let η : (I → Ω) → ℝ := fun y => ∏ i, ν i (y i)
  let F : A → (I → Ω) → Prop := fun x y => (∑ i, f i (y i)) = target x
  let Z := ∑ xy : A × (I → Ω), if F xy.1 xy.2 then μ xy.1*η xy.2 else 0
  let marginal := fun x : A => (∑ y : I → Ω, if F x y then μ x*η y else 0)/Z
  have hc : 0 < (1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) := by positivity
  have hcompletion (x : A) :
      (1-ε)*(1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) ≤ (∑ y, if F x y then η y else 0) ∧
      (∑ y, if F x y then η y else 0) ≤ (1+ε)*(1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) := by
    have hh := weighted_sum_completion_probability_bounds ν hνmass f ρ hρ hgap ε hmix (target x)
    simpa only [F,η,div_eq_mul_inv,one_mul] using hh
  obtain ⟨hpos,hpoint⟩ := conditioned_product_marginal_density μ η hμ hmass F
    (1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) ε hc hε hεhalf hcompletion
  change 0 < Z at hpos
  change 0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧ _
  refine ⟨hpos,?_,?_,hpoint⟩
  · intro x
    apply div_nonneg _ hpos.le
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact mul_nonneg (hμ x) (Finset.prod_nonneg (fun i _ => hν i (y i)))
    · rfl
  · have he : (∑ x : A, ∑ y : I → Ω, if F x y then μ x*η y else 0) = Z := by
      dsimp only [Z]
      rw [Fintype.sum_prod_type]
    dsimp only [marginal]
    rw [← Finset.sum_div,he,div_self hpos.ne']
end BinaryAdjacencyRank
