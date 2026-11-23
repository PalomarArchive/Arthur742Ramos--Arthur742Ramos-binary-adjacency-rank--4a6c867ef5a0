module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The second/fourth-moment small-ball estimate used for random balanced
signs. All constants are explicit and the physical law may be nonuniform. -/
theorem small_ball_mass_of_second_fourth_moments {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hsecond : 1 ≤ ∑ x, μ x * X x ^ 2)
    (hfourth : (∑ x, μ x * X x ^ 4) ≤ 12) :
    (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x else 0 := by
  let S := ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x * X x ^ 2 else 0
  let P := ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x else 0
  let Q := ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x * X x ^ 4 else 0
  have hS : (1 / 2 : ℝ) ≤ S := by
    have hpoint : ∀ x : Ω, μ x * X x ^ 2 ≤ (1 / 2 : ℝ) * μ x +
        (if 1 / 2 ≤ X x ^ 2 then μ x * X x ^ 2 else 0) := by
      intro x
      by_cases hx : 1 / 2 ≤ X x ^ 2
      · simp only [hx, ite_true]
        have hh := hμ x
        linarith only [hh]
      · simp only [hx, ite_false, add_zero]
        have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (hμ x)
        linarith only [hh]
    have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass] at hh
    change (∑ x, μ x * X x ^ 2) ≤ (1 / 2 : ℝ) * 1 + S at hh
    linarith only [hh, hsecond]
  have hP : 0 ≤ P := Finset.sum_nonneg (fun x _ => by split_ifs; exact hμ x; rfl)
  have hQ : Q ≤ 12 := by
    apply le_trans ?_ hfourth
    apply Finset.sum_le_sum
    intro x hx
    split_ifs
    · rfl
    · exact mul_nonneg (hμ x) (by positivity)
  have hcs : S ^ 2 ≤ P * Q := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · intro x hx
      split_ifs; exact hμ x; rfl
    · intro x hx
      split_ifs
      · exact mul_nonneg (hμ x) (by positivity)
      · rfl
    · intro x hx
      split_ifs <;> nlinarith only []
  have hh := mul_le_mul_of_nonneg_left hQ hP
  change (1 / 48 : ℝ) ≤ P
  nlinarith only [hcs, hh, hS]

end BinaryAdjacencyRank
