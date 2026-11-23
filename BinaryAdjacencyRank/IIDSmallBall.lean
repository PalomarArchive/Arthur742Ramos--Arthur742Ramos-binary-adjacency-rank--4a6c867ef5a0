module

public import BinaryAdjacencyRank.IIDExponentialBound

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The physical product of normalized finite weights is normalized. -/
theorem finite_iid_mass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hmass : ∑ x, μ x = 1) (N : ℕ) : (∑ ω : Fin N → Ω, ∏ i, μ (ω i)) = 1 := by
  have hh := Fintype.prod_sum (fun (_ : Fin N) (x : Ω) => μ x)
  rw [show (∏ _i : Fin N, ∑ x : Ω, μ x) = 1 by simp only [hmass, Finset.prod_const_one]] at hh
  exact hh.symm

/-- A small-ball event of mass at least 1/48 gives a fixed negative
exponential moment for its indicator. -/
theorem small_ball_indicator_neg_mgf {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (good : Ω → Prop) [DecidablePred good]
    (hgood : (1 / 48 : ℝ) ≤ ∑ x : Ω, if good x then μ x else 0) :
    (∑ x : Ω, μ x * Real.exp (-(if good x then (1 : ℝ) else 0))) ≤ Real.exp (-1 / 96) := by
  let p := ∑ x : Ω, if good x then μ x else 0
  have hp : 0 ≤ p := Finset.sum_nonneg (fun x _ => by split_ifs; exact hμ x; rfl)
  have heq : (∑ x : Ω, μ x * Real.exp (-(if good x then (1 : ℝ) else 0))) =
      1 - (1 - Real.exp (-1)) * p := by
    have hpoint (x : Ω) : μ x * Real.exp (-(if good x then (1 : ℝ) else 0)) =
        μ x - (1 - Real.exp (-1)) * (if good x then μ x else 0) := by
      split_ifs <;> norm_num <;> ring
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hh
    simpa only [Real.exp_neg, one_div] using hr
  have hprod := mul_le_mul_of_nonneg_right (by linarith only [hhalf] : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1)) hp
  rw [heq]
  have he := Real.add_one_le_exp (-1 / 96)
  change (1 / 48 : ℝ) ≤ p at hgood
  linarith only [hprod, hgood, he]

/-- Independent trials contain a linear number of
small-ball successes except with probability exp(-N/192). -/
theorem finite_iid_small_ball_count_lower_tail {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (good : Ω → Prop) [DecidablePred good]
    (hgood : (1 / 48 : ℝ) ≤ ∑ x : Ω, if good x then μ x else 0) (N : ℕ) :
    (∑ ω : Fin N → Ω, if (∑ i : Fin N, if good (ω i) then (1 : ℝ) else 0) ≤ (N : ℝ) / 192
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ) / 192) := by
  let Y : Ω → ℝ := fun x => -(if good x then (1 : ℝ) else 0)
  have hmgf := small_ball_indicator_neg_mgf μ hμ hmass good hgood
  have hh := finite_iid_exponential_tail μ Y hμ (Real.exp (-1 / 96)) hmgf N (-(N : ℝ) / 192)
  have hcond (ω : Fin N → Ω) : -(N : ℝ) / 192 ≤ ∑ i, Y (ω i) ↔
      (∑ i : Fin N, if good (ω i) then (1 : ℝ) else 0) ≤ (N : ℝ) / 192 := by
    dsimp [Y]
    rw [Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [hcond] at hh
  have heq : Real.exp (-(-(N : ℝ) / 192)) * Real.exp (-1 / 96) ^ N = Real.exp (-(N : ℝ) / 192) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq heq

end BinaryAdjacencyRank
