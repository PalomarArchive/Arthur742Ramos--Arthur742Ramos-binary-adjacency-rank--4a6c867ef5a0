module

public import BinaryAdjacencyRank.IIDSmallBall
public import BinaryAdjacencyRank.ExponentialSquareMoment

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A pointwise small-ball mass gives a uniform exponentially small lower
tail for the empirical absolute mean under the actual finite product law. -/
theorem finite_iid_absolute_mean_lower_tail {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hsmall : (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x else 0) (N : ℕ) :
    (∑ ω : Fin N → Ω, if (∑ i, |X (ω i)|) ≤ (N : ℝ) / 384
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ) / 192) := by
  have hpoint (x : Ω) : (if 1 / 2 ≤ X x ^ 2 then (1 / 2 : ℝ) else 0) ≤ |X x| := by
    by_cases hx : 1 / 2 ≤ X x ^ 2
    · simp only [hx, ite_true]
      have hs := sq_abs (X x)
      have ha := abs_nonneg (X x)
      by_contra h
      have hlt : |X x| < 1 / 2 := lt_of_not_ge h
      nlinarith only [hs, ha, hx, hlt]
    · simp only [hx, ite_false]
      exact abs_nonneg _
  have hcount (ω : Fin N → Ω) :
      (∑ i : Fin N, if 1 / 2 ≤ X (ω i) ^ 2 then (1 : ℝ) else 0) / 2 ≤ ∑ i, |X (ω i)| := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hpoint (ω i))
    have heq : (∑ i : Fin N, if 1 / 2 ≤ X (ω i) ^ 2 then (1 / 2 : ℝ) else 0) =
        (∑ i : Fin N, if 1 / 2 ≤ X (ω i) ^ 2 then (1 : ℝ) else 0) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> norm_num
    rwa [heq] at hh
  apply le_trans ?_ (finite_iid_small_ball_count_lower_tail μ hμ hmass (fun x => 1 / 2 ≤ X x ^ 2) hsmall N)
  apply Finset.sum_le_sum
  intro ω hω
  have hprod : 0 ≤ ∏ i, μ (ω i) := Finset.prod_nonneg (fun i _ => hμ (ω i))
  by_cases hb : (∑ i, |X (ω i)|) ≤ (N : ℝ) / 384
  · have hc : (∑ i : Fin N, if 1 / 2 ≤ X (ω i) ^ 2 then (1 : ℝ) else 0) ≤ (N : ℝ) / 192 := by
      linarith only [hcount ω, hb]
    simp only [hb, hc, ite_true, le_refl]
  · simp only [hb, ite_false]
    split_ifs; exact hprod; rfl

/-- A sub-Gaussian MGF gives an exponentially small upper tail for the
empirical squared norm. This is the net-wise operator-norm estimate. -/
theorem finite_iid_square_mean_upper_tail {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmgf : ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * X x)) ≤ Real.exp (t ^ 2)) (N : ℕ) :
    (∑ ω : Fin N → Ω,
      if (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, X (ω i) ^ 2
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ)) := by
  have hh := finite_iid_exponential_linear_tail μ (fun x => X x ^ 2 / 16) hμ (3 * Real.exp 1)
    (by positivity) (finite_subgaussian_exponential_square μ X hμ hmass hmgf) N
  have hcond (ω : Fin N → Ω) :
      (Real.log (3 * Real.exp 1) + 1) * N ≤ ∑ i, X (ω i) ^ 2 / 16 ↔
      (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, X (ω i) ^ 2 := by
    rw [← Finset.sum_div]
    constructor <;> intro h <;> linarith only [h]
  simpa only [hcond] using hh

end BinaryAdjacencyRank
