module

public import BinaryAdjacencyRank.RademacherMoments

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The pairwise squared-difference identity behind the second moment
of a uniformly matched balanced sign vector. -/
theorem sum_pairwise_squared_differences {I : Type*} [Fintype I] (y : I → ℝ) :
    (∑ i : I, ∑ j : I, (y i - y j) ^ 2) =
      2 * Fintype.card I * (∑ i : I, y i ^ 2) - 2 * (∑ i : I, y i) ^ 2 := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

/-- Every perfect matching has squared coefficient sum at most twice the
squared norm, independently of the chosen permutation of its positions. -/
theorem matching_difference_squared_sum_le (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (σ : Equiv.Perm (Fin n × ZMod 2)) :
    (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) ≤
      2 * (∑ i : Fin n × ZMod 2, y i ^ 2) := by
  have hpoint : ∀ i : Fin n,
      (y (σ (i, 0)) - y (σ (i, 1))) ^ 2 ≤ 2 * (y (σ (i, 0)) ^ 2 + y (σ (i, 1)) ^ 2) := by
    intro i
    nlinarith only [sq_nonneg (y (σ (i, 0)) + y (σ (i, 1)))]
  have htwo (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    simp
  calc
    _ ≤ ∑ i : Fin n, 2 * (y (σ (i, 0)) ^ 2 + y (σ (i, 1)) ^ 2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = 2 * (∑ i : Fin n × ZMod 2, y (σ i) ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [htwo]
      rw [Finset.mul_sum]
    _ = _ := by rw [Equiv.sum_comp σ (fun i => y i ^ 2)]

/-- Conditional on any matching, the independently oriented sum has fourth
moment at most twelve on the unit sphere. This is the exact finite-sample
input for the balanced-sign construction in Lemma 6. -/
theorem oriented_matching_fourth_moment_le_twelve (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1)
    (σ : Equiv.Perm (Fin n × ZMod 2)) :
    ((∑ ε : Fin n → ZMod 2,
      (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ 4) / (2 : ℝ) ^ n) ≤ 12 := by
  have hh := rademacher_fourth_moment_le n (fun i => y (σ (i, 0)) - y (σ (i, 1)))
  have hS : (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) ≤ 2 := by
    simpa only [hy, mul_one] using matching_difference_squared_sum_le n y σ
  have hS₀ : 0 ≤ (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) ^ 2 ≤ 4 := by
    nlinarith only [hS₀, hS]
  linarith only [hh, hsq]

end BinaryAdjacencyRank
