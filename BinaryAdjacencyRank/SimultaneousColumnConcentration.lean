module
public import BinaryAdjacencyRank.ApproximateMeanConcentration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A normalized finite law with exceptional mass below one has a positive
mass outcome outside that event. -/
theorem exists_positive_mass_outside_event {Ω : Type*} [Fintype Ω]
    (ν : Ω → ℝ) (hmass : ∑ x, ν x = 1) (P : Ω → Prop) [DecidablePred P]
    (hP : (∑ x, if P x then ν x else 0) < 1) :
    ∃ x, 0 < ν x ∧ ¬P x := by
  by_contra h
  have hpoint (x : Ω) : ν x ≤ if P x then ν x else 0 := by
    by_cases hp : P x
    · rw [if_pos hp]
    · rw [if_neg hp]
      apply le_of_not_gt
      intro hpos
      exact h ⟨x,hpos,hp⟩
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  rw [hmass] at hh
  exact not_le_of_gt hP hh

/-- Simultaneous column concentration under an actual marginal density
bound; columns need not be independent of one another. -/
theorem simultaneous_column_tail_of_density {I J Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype Ω]
    (μ : I → Ω → ℝ) (X : J → I → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ j i x, 0 ≤ X j i x ∧ X j i x ≤ 1)
    (a : J → I → ℝ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ j i, |(∑ x, μ i x * X j i x)-a j i| ≤ δ)
    (ν : (I → Ω) → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i)))
    [DecidablePred (fun ω : I → Ω => ∃ j : J,
      ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)|)] :
    (∑ ω : I → Ω, if ∃ j : J,
      ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)| then ν ω else 0) ≤
        (Fintype.card J : ℝ)*C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  classical
  let Bad : J → (I → Ω) → Prop := fun j ω =>
    ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)|
  letI : ∀ j, DecidablePred (Bad j) := fun _ _ => Classical.propDecidable _
  have hbound (j : J) : (∑ ω : I → Ω, if Bad j ω then ν ω else 0) ≤
      C*(2*Real.exp (-ε^2/(4*Fintype.card I))) :=
    density_sum_tail_of_approximate_means μ (X j) hμ hmass (hX j) (a j) δ ε hδ hε (hmean j) ν C hC hdensity
  have hu := finite_weighted_event_union_bound ν hν Bad
  calc
    _ ≤ ∑ j : J, ∑ ω : I → Ω, if Bad j ω then ν ω else 0 := hu
    _ ≤ ∑ _j : J, C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := Finset.sum_le_sum (fun j _ => hbound j)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
/-- With a strict finite union budget, a positive-mass physical tuple has
every column close to its prescribed mean at once. -/
theorem exists_positive_mass_good_columns {I J Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype Ω]
    (μ : I → Ω → ℝ) (X : J → I → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ j i x, 0 ≤ X j i x ∧ X j i x ≤ 1)
    (a : J → I → ℝ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ j i, |(∑ x, μ i x * X j i x)-a j i| ≤ δ)
    (ν : (I → Ω) → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hνmass : ∑ ω, ν ω = 1)
    (C : ℝ) (hC : 0 ≤ C) (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i)))
    (hsmall : (Fintype.card J : ℝ)*C*(2*Real.exp (-ε^2/(4*Fintype.card I))) < 1) :
    ∃ ω : I → Ω, 0 < ν ω ∧ ∀ j : J,
      |(∑ i, X j i (ω i))-(∑ i, a j i)| < ε+(Fintype.card I : ℝ)*δ := by
  classical
  let P : (I → Ω) → Prop := fun ω => ∃ j : J,
    ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)|
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  have hh := simultaneous_column_tail_of_density μ X hμ hmass hX a δ ε hδ hε hmean ν hν C hC hdensity
  obtain ⟨ω,hpos,hgood⟩ := exists_positive_mass_outside_event ν hνmass P (hh.trans_lt hsmall)
  exact ⟨ω,hpos,fun j => lt_of_not_ge (fun h => hgood ⟨j,h⟩)⟩
end BinaryAdjacencyRank
