module
public import BinaryAdjacencyRank.FiniteConditionalDensity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Almost uniform completion probabilities control the actual marginal of
a finite product law conditioned on a joint compatibility event. -/
theorem conditioned_product_marginal_density {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)]
    (c ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hcompletion : ∀ x, (1-ε)*c ≤ (∑ y : Ξ, if F x y then ν y else 0) ∧
      (∑ y : Ξ, if F x y then ν y else 0) ≤ (1+ε)*c) :
    let Z := ∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0
    0 < Z ∧ ∀ x : Ω,
      (1-4*ε)*μ x ≤ (∑ y : Ξ, if F x y then μ x*ν y else 0)/Z ∧
      (∑ y : Ξ, if F x y then μ x*ν y else 0)/Z ≤ (1+4*ε)*μ x := by
  classical
  let f : Ω → ℝ := fun x => ∑ y : Ξ, if F x y then ν y else 0
  have hrow (x : Ω) : (∑ y : Ξ, if F x y then μ x*ν y else 0) = μ x*f x := by
    dsimp only [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  have hZ : (∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0) = ∑ x, μ x*f x := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun x _ => hrow x)
  obtain ⟨hpos,_,hpoint⟩ := finite_conditional_density_comparison μ f hμ hmass c ε hc hε hεhalf hcompletion
  dsimp only
  rw [hZ]
  refine ⟨hpos,?_⟩
  intro x
  rw [hrow]
  exact hpoint x

/-- The same completion estimate transfers every event on the exposed
block directly from the independent law to the actual conditioned product. -/
theorem conditioned_product_first_event_bound {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)]
    (c ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hcompletion : ∀ x, (1-ε)*c ≤ (∑ y : Ξ, if F x y then ν y else 0) ∧
      (∑ y : Ξ, if F x y then ν y else 0) ≤ (1+ε)*c)
    (P : Ω → Prop) [DecidablePred P] :
    (∑ xy : Ω × Ξ, if F xy.1 xy.2 ∧ P xy.1 then μ xy.1*ν xy.2 else 0) /
      (∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0) ≤
        (1+4*ε)*(∑ x : Ω, if P x then μ x else 0) := by
  classical
  let Z := ∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0
  let marginal := fun x : Ω => (∑ y : Ξ, if F x y then μ x*ν y else 0)/Z
  have hpoint := (conditioned_product_marginal_density μ ν hμ hmass F c ε hc hε hεhalf hcompletion).2
  have hh := finite_event_mass_of_density_bound μ marginal (1+4*ε) (fun x => (hpoint x).2) P
  have he : (∑ xy : Ω × Ξ, if F xy.1 xy.2 ∧ P xy.1 then μ xy.1*ν xy.2 else 0)/Z =
      ∑ x : Ω, if P x then marginal x else 0 := by
    rw [Fintype.sum_prod_type,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hp : P x
    · simp only [hp,and_true,ite_true]
      rfl
    · simp only [hp,and_false,ite_false,Finset.sum_const_zero,zero_div]
  rw [he]
  exact hh
end BinaryAdjacencyRank
