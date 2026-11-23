module
public import BinaryAdjacencyRank.DependentDegreeConcentration
public import BinaryAdjacencyRank.FiniteConditionalTransport
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A degree tail on an exposed center and neighbor block is the exact
same event in the original reference law, with its actual pushforward
marginal. Neighbor positions may have different physical trace-cell types. -/
theorem reference_exposed_degree_tail {C I X : Type*} {Y : I → Type*}
    [Fintype C] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype X] [∀ i, Fintype (Y i)]
    (ν : C → ℝ) (expose : C → X × (∀ i, Y i))
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x=1)
    (μ : ∀ i, Y i → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y)=1)
    (edge : X → ∀ i, Y i → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η D : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (hdensity : ∀ xy, (∑ c, if expose c=xy then ν c else 0) ≤
      D*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ c, if ε+(Fintype.card I:ℝ)*δ ≤
      |(∑ i, edge (expose c).1 i ((expose c).2 i))-(Fintype.card I:ℝ)/2|
      then ν c else 0) ≤ D*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  classical
  letI : DecidableEq (X × (∀ i, Y i)) := Classical.decEq _
  let P := fun xy : X × (∀ i, Y i) => ε+(Fintype.card I:ℝ)*δ ≤
    |(∑ i, edge xy.1 i (xy.2 i))-(Fintype.card I:ℝ)/2|
  have heq := finite_pushforward_expectation ν expose (fun xy => if P xy then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at heq
  rw [heq]
  apply conditional_center_degree_tail_dependent μ₀ hμ₀ hmass₀ μ hμ hmass edge hedge bad δ ε η D
    hδ hε hD hbad hmean (fun xy => ∑ c, if expose c=xy then ν c else 0)
  intro xy
  convert hdensity xy using 1
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> rfl

/-- Splitting a large target neighborhood into two exposed parts gives a
degree tail without exposing the full neighborhood under sum conditioning. -/
theorem finite_split_degree_tail {C : Type*} [Fintype C]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (A B : C → ℝ)
    (a b t u α β : ℝ)
    (hA : (∑ c, if t ≤ |A c-a| then ν c else 0) ≤ α)
    (hB : (∑ c, if u ≤ |B c-b| then ν c else 0) ≤ β) :
    (∑ c, if t+u ≤ |A c+B c-(a+b)| then ν c else 0) ≤ α+β := by
  classical
  have hpoint (c : C) :
      (if t+u ≤ |A c+B c-(a+b)| then ν c else 0) ≤
      (if t ≤ |A c-a| then ν c else 0)+(if u ≤ |B c-b| then ν c else 0) := by
    by_cases h : t+u ≤ |A c+B c-(a+b)|
    · rw [if_pos h]
      by_cases h₁ : t ≤ |A c-a|
      · rw [if_pos h₁]
        split_ifs <;> linarith only [hν c]
      · have h₂ : u ≤ |B c-b| := by
          have hh := abs_add_le (A c-a) (B c-b)
          rw [show (A c-a)+(B c-b)=A c+B c-(a+b) by ring] at hh
          linarith only [h,hh,lt_of_not_ge h₁]
        rw [if_neg h₁,if_pos h₂,zero_add]
    · rw [if_neg h]
      exact add_nonneg (by split_ifs; exact hν c; rfl) (by split_ifs; exact hν c; rfl)
  have hh := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset C)) => hpoint c)
  rw [Finset.sum_add_distrib] at hh
  linarith only [hh,hA,hB]
end BinaryAdjacencyRank
