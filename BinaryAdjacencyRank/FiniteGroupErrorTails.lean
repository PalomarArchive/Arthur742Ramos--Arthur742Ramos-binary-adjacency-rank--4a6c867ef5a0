module
public import BinaryAdjacencyRank.GenericPacket
public import BinaryAdjacencyRank.FiniteTupleTargets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite Chebyshev inequality with the exact weighted second moment. -/
theorem finite_deviation_tail_of_second_moment {Ω : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (m V T : ℝ) (hT : 0 < T)
    (hV : (∑ x, μ x*(Z x-m)^2) ≤ V) :
    (∑ x, if T ≤ |Z x-m| then μ x else 0) ≤ V/T^2 := by
  classical
  have hpoint (x : Ω) : (if T ≤ |Z x-m| then μ x else 0)*T^2 ≤ μ x*(Z x-m)^2 := by
    by_cases hx : T ≤ |Z x-m|
    · rw [if_pos hx]
      have hh := pow_le_pow_left₀ hT.le hx 2
      rw [sq_abs] at hh
      exact mul_le_mul_of_nonneg_left hh (hμ x)
    · rw [if_neg hx,zero_mul]
      exact mul_nonneg (hμ x) (sq_nonneg _)
  apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun x _ => hpoint x)).trans hV

/-- All group error sums obey their mean-plus-threshold bounds outside
an event controlled by the sum of their Chebyshev budgets. -/
theorem finite_group_error_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B V T : J → ℝ)
    (hmean : ∀ j, |m j| ≤ B j) (hT : ∀ j, 0 < T j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ V j) :
    (∑ x, if ∃ j, B j+T j ≤ |Z j x| then μ x else 0) ≤ ∑ j, V j/(T j)^2 := by
  classical
  let E : J → Ω → Prop := fun j x => B j+T j ≤ |Z j x|
  have hbound (j : J) : (∑ x, if E j x then μ x else 0) ≤ V j/(T j)^2 := by
    have himp (x : Ω) (hx : E j x) : T j ≤ |Z j x-m j| := by
      have hh := abs_sub_le (Z j x) (m j) 0
      simp only [sub_zero] at hh
      dsimp only [E] at hx
      linarith only [hh,hx,hmean j]
    exact (finite_weighted_event_mass_mono μ hμ (E j) (fun x => T j ≤ |Z j x-m j|) himp).trans
      (finite_deviation_tail_of_second_moment μ (Z j) hμ (m j) (V j) (T j) (hT j) (hV j))
  exact (finite_weighted_event_union_bound μ hμ E).trans
    (Finset.sum_le_sum (fun j _ => hbound j))
end BinaryAdjacencyRank
