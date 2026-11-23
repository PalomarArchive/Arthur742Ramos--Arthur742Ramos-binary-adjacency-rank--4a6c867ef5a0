module
public import BinaryAdjacencyRank.FiniteConditionalTransport
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning on an exposed physical event commutes exactly with
pushing the reference law to its actual physical vertices. This retains
zero-mass packets as well as every positive physical tuple. -/
theorem finite_pushforward_conditioned_law {C A : Type*} [Fintype C]
    [DecidableEq A] (μ : C → ℝ) (f : C → A) (P : A → Prop) [DecidablePred P]
    (Z : ℝ) (a : A) :
    (∑ c, if f c=a then (if P (f c) then μ c/Z else 0) else 0)=
      if P a then (∑ c, if f c=a then μ c else 0)/Z else 0 := by
  by_cases hp : P a
  · rw [if_pos hp,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hf : f c=a
    · simp only [hf,hp,ite_true]
    · rw [if_neg hf,if_neg hf,zero_div]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hf : f c=a
    · simp only [hf,hp,ite_false,ite_true]
    · exact if_neg hf

/-- Every exposed edge covariance is exactly its covariance under the
pushforward of the single global reference law. It can therefore be
bounded by the three- or four-position marginal comparison. -/
theorem finite_pushforward_covariance_identity {C A : Type*} [Fintype C] [Fintype A]
    (μ : C → ℝ) (f : C → A) (g h : A → ℝ) :
    (∑ c, μ c*g (f c)*h (f c))-(∑ c, μ c*g (f c))*(∑ c, μ c*h (f c))=
      (∑ a, (∑ c, if f c=a then μ c else 0)*g a*h a)-
        (∑ a, (∑ c, if f c=a then μ c else 0)*g a)*
          (∑ a, (∑ c, if f c=a then μ c else 0)*h a) := by
  classical
  simp_rw [mul_assoc]
  rw [finite_pushforward_expectation μ f (fun a => g a*h a),
    finite_pushforward_expectation μ f g,finite_pushforward_expectation μ f h]
end BinaryAdjacencyRank
