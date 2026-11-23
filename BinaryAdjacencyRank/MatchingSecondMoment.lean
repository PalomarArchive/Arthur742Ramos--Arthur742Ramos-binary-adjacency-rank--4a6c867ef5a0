module

public import BinaryAdjacencyRank.MatchingGeometry
public import BinaryAdjacencyRank.PermutationPairAverage

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact second moment of the random-matching construction, including
both the uniform matching permutation and independent pair orientations. -/
theorem oriented_matching_second_moment_average (n : ℕ) (hn : 0 < n)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (hzero : (∑ i, y i) = 0) :
    ((∑ σ : Equiv.Perm (Fin n × ZMod 2), ∑ ε : Fin n → ZMod 2,
      (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ 2) /
      ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n)) =
        (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  let I := Fin n × ZMod 2
  let P : ℝ := Fintype.card (Equiv.Perm I)
  let d : ℝ := 2 * (n : ℝ)
  let A : ℝ := ∑ σ : Equiv.Perm I, ∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2
  have hP : 0 < P := by dsimp [P]; exact_mod_cast Fintype.card_pos
  have hd : 0 < d := by dsimp [d]; positivity
  have hden : 0 < d - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith only [hn']
  have hdim : (Fintype.card I : ℝ) = d := by
    simp only [I, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, d]
    ring
  have hpairtotal : (∑ i : I, ∑ j : I, (y i - y j) ^ 2) = 2 * d := by
    rw [sum_pairwise_squared_differences, hy, hzero, hdim]
    ring
  have hpair (i : Fin n) :
      (d - 1) * (∑ σ : Equiv.Perm I, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) = 2 * P := by
    have hij : (i, (0 : ZMod 2)) ≠ (i, (1 : ZMod 2)) := by simp
    have hh := permutation_pair_sum_identity (fun i j : I => (y i - y j) ^ 2)
      (by intro i; simp) (i, 0) (i, 1) hij
    have hcardpos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨(i, 0)⟩
    rw [Nat.cast_mul, Nat.cast_sub hcardpos, Nat.cast_one, hdim, hpairtotal] at hh
    change d * (d - 1) * (∑ σ : Equiv.Perm I, (y (σ (i, 0)) - y (σ (i, 1))) ^ 2) = P * (2 * d) at hh
    apply mul_left_cancel₀ hd.ne'
    nlinarith only [hh]
  have htotal : (d - 1) * A = 2 * (n : ℝ) * P := by
    dsimp [A]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hpair]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpower : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    _ = ((2 : ℝ) ^ n * A) / (P * (2 : ℝ) ^ n) := by
      congr 1
      have hinner (σ : Equiv.Perm I) := (rademacher_second_fourth_moments n
        (fun i => y (σ (i, 0)) - y (σ (i, 1)))).1
      simp_rw [hinner]
      rw [← Finset.mul_sum]
    _ = A / P := by field_simp
    _ = _ := by
      apply (div_eq_div_iff hP.ne' hden.ne').mpr
      dsimp [d] at htotal
      nlinarith only [htotal]

end BinaryAdjacencyRank
