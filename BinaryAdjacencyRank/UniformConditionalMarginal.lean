module
public import BinaryAdjacencyRank.ConditionalProductMarginal
public import BinaryAdjacencyRank.UniformCompletionBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Uniform Fourier mixing of the unexposed rows gives the actual exposed
block marginal after sum conditioning, with normalization and both density
bounds. The completion target may depend arbitrarily on the exposed block. -/
theorem uniform_completion_conditioned_marginal {Ω I E : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (target : Ω → E) :
    let Z := ∑ xy : Ω × (∀ i, X i), if (∑ i, f i (xy.2 i)) = target xy.1
      then μ xy.1 * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0
    let marginal := fun x : Ω =>
      (∑ y : (∀ i, X i), if (∑ i, f i (y i)) = target x
        then μ x * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0)/Z
    0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧
      ∀ x, (1-4*ε)*μ x ≤ marginal x ∧ marginal x ≤ (1+4*ε)*μ x := by
  classical
  let Y := (∀ i, X i)
  let ν : Y → ℝ := fun _ => 1/(Fintype.card Y : ℝ)
  let F : Ω → Y → Prop := fun x y => (∑ i, f i (y i)) = target x
  let Z := ∑ xy : Ω × Y, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0
  let marginal := fun x : Ω => (∑ y : Y, if F x y then μ x*ν y else 0)/Z
  have hc : 0 < (1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) := by positivity
  have hcompletion (x : Ω) :
      (1-ε)*(1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) ≤ (∑ y : Y, if F x y then ν y else 0) ∧
      (∑ y : Y, if F x y then ν y else 0) ≤ (1+ε)*(1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) := by
    have hh := uniform_sum_completion_probability_bounds f ρ hρ hgap ε hmix (target x)
    have he : (∑ y : Y, if F x y then ν y else 0) =
        ((Finset.univ.filter (fun y : Y => F x y)).card : ℝ)/Fintype.card Y := by
      dsimp only [ν]
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      ring
    rw [he]
    simpa only [div_eq_mul_inv,one_mul,Y,F] using hh
  obtain ⟨hpos,hpoint⟩ := conditioned_product_marginal_density μ ν hμ hmass F
    (1/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ)) ε hc hε hεhalf hcompletion
  change 0 < Z at hpos
  change 0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧ _
  refine ⟨hpos,?_,?_,hpoint⟩
  · intro x
    apply div_nonneg _ hpos.le
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact mul_nonneg (hμ x) (by dsimp [ν]; positivity)
    · rfl
  · have he : (∑ x : Ω, ∑ y : Y, if F x y then μ x*ν y else 0) = Z := by
      dsimp only [Z]
      rw [Fintype.sum_prod_type]
    dsimp only [marginal]
    rw [← Finset.sum_div,he,div_self hpos.ne']
end BinaryAdjacencyRank
