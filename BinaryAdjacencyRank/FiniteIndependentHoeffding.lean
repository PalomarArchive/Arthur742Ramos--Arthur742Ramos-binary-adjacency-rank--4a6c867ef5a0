module

public import BinaryAdjacencyRank.FiniteHoeffdingMGF
public import BinaryAdjacencyRank.FiniteSubgaussianTail
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact normalization of a finite product law with varying marginals. -/
theorem finite_independent_mass {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) :
    (∑ ω : I → Ω, ∏ i, μ i (ω i)) = 1 := by
  rw [← Fintype.prod_sum (fun i (x : Ω) => μ i x)]
  simp only [hmass, Finset.prod_const_one]

/-- Hoeffding MGF for independent centered bounded finite variables,
including nonidentical rounding probabilities at different coordinates. -/
theorem finite_independent_centered_exponential_sum {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω]
    (μ Z : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1) (t : ℝ) :
    (∑ ω : I → Ω, (∏ i, μ i (ω i)) * Real.exp (t * (∑ i, Z i (ω i)))) ≤
      Real.exp (t ^ 2 * Fintype.card I / 2) := by
  have heq :
      (∑ ω : I → Ω, (∏ i, μ i (ω i)) * Real.exp (t * (∑ i, Z i (ω i)))) =
      ∏ i : I, (∑ x : Ω, μ i x * Real.exp (t * Z i x)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (x : Ω) => μ i x * Real.exp (t * Z i x))]
  rw [heq]
  calc
    _ ≤ ∏ _i : I, Real.exp (t ^ 2 / 2) := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hμ i x) (Real.exp_pos _).le))
      (fun i _ => finite_centered_bounded_exponential_sum (μ i) (Z i) (hμ i) (hmass i) (hmean i) (hbound i) t)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      congr 1
      ring

/-- A simultaneous-rounding-ready physical Hoeffding tail, with an
explicit finite product weight and dimension-dependent variance scale. -/
theorem finite_independent_bounded_sum_abs_tail {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty I]
    (μ Z : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ ω : I → Ω, if ε ≤ |∑ i, Z i (ω i)| then ∏ i, μ i (ω i) else 0) ≤
      2 * Real.exp (-ε ^ 2 / (4 * Fintype.card I)) := by
  let N : ℝ := Fintype.card I
  let ν : (I → Ω) → ℝ := fun ω => ∏ i, μ i (ω i)
  let X : (I → Ω) → ℝ := fun ω => (∑ i, Z i (ω i)) / Real.sqrt N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hν : ∀ ω, 0 ≤ ν ω := fun ω => Finset.prod_nonneg (fun i _ => hμ i (ω i))
  have hmgf (t : ℝ) : (∑ ω : I → Ω, ν ω * Real.exp (t * X ω)) ≤ Real.exp (t ^ 2) := by
    have heq (ω : I → Ω) : t * X ω = (t / Real.sqrt N) * (∑ i, Z i (ω i)) := by dsimp [X]; ring
    simp_rw [heq]
    have hh := finite_independent_centered_exponential_sum μ Z hμ hmass hmean hbound (t / Real.sqrt N)
    have hscale : (t / Real.sqrt N) ^ 2 * N / 2 = t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hN.le]
      field_simp
    have hexp : (t / Real.sqrt N) ^ 2 * N / 2 ≤ t ^ 2 := by rw [hscale]; nlinarith only [sq_nonneg t]
    exact hh.trans (Real.exp_le_exp.mpr hexp)
  have hh := finite_subgaussian_abs_tail ν X hν hmgf (ε / Real.sqrt N) (by positivity)
  have hcond (ω : I → Ω) : ε / Real.sqrt N ≤ |X ω| ↔ ε ≤ |∑ i, Z i (ω i)| := by
    dsimp [X]
    rw [abs_div, abs_of_pos hroot]
    exact div_le_div_iff_of_pos_right hroot
  simp_rw [hcond] at hh
  have hexp : -(ε / Real.sqrt N) ^ 2 / 4 = -ε ^ 2 / (4 * N) := by
    rw [div_pow, Real.sq_sqrt hN.le]
    ring
  rw [hexp] at hh
  exact hh

end BinaryAdjacencyRank
