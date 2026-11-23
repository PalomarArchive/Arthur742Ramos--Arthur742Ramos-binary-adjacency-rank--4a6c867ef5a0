module

public import BinaryAdjacencyRank.MatchingSecondMoment
public import BinaryAdjacencyRank.SmallBallMoments

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The uniform matching-and-orientation law has a fixed positive
small-ball probability for every unit vector perpendicular to the constants.
This is the pointwise probabilistic input for the finite net argument. -/
theorem oriented_matching_small_ball (n : ℕ) (hn : 0 < n)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (hzero : (∑ i, y i) = 0) :
    (1 / 48 : ℝ) ≤
      ((Finset.univ.filter (fun ω : Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2) =>
        1 / 2 ≤ (∑ i : Fin n,
          (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)) ^ 2)).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n) := by
  let I := Fin n × ZMod 2
  let Ω := Equiv.Perm I × (Fin n → ZMod 2)
  let X : Ω → ℝ := fun ω => ∑ i : Fin n,
    (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)
  let D : ℝ := (Fintype.card (Equiv.Perm I) : ℝ) * (2 : ℝ) ^ n
  let μ : Ω → ℝ := fun _ => 1 / D
  have hD : 0 < D := by
    dsimp [D]
    have hP : (0 : ℝ) < Fintype.card (Equiv.Perm I) := by exact_mod_cast Fintype.card_pos
    positivity
  have hcard : (Fintype.card Ω : ℝ) = D := by
    simp only [Ω, D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmass : (∑ ω : Ω, μ ω) = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  have hmoment (k : ℕ) : (∑ ω : Ω, μ ω * X ω ^ k) =
      (∑ σ : Equiv.Perm I, ∑ ε : Fin n → ZMod 2,
        (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ k) / D := by
    simp only [μ, one_div_mul_eq_div, ← Finset.sum_div]
    rw [Fintype.sum_prod_type]
  have hsecond : 1 ≤ ∑ ω : Ω, μ ω * X ω ^ 2 := by
    rw [hmoment 2, oriented_matching_second_moment_average n hn y hy hzero]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply (le_div_iff₀ (by linarith only [hn'] : 0 < 2 * (n : ℝ) - 1)).mpr
    linarith
  have hfourth : (∑ ω : Ω, μ ω * X ω ^ 4) ≤ 12 := by
    rw [hmoment 4]
    apply (div_le_iff₀ hD).mpr
    have hpower : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpoint (σ : Equiv.Perm I) :
        (∑ ε : Fin n → ZMod 2,
          (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ 4) ≤
          12 * (2 : ℝ) ^ n :=
      (div_le_iff₀ hpower).mp (oriented_matching_fourth_moment_le_twelve n y hy σ)
    have hh := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm I))) => hpoint σ)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    dsimp [D]
    nlinarith only [hh]
  have hsmall := small_ball_mass_of_second_fourth_moments μ X (by intro ω; dsimp [μ]; positivity)
    hmass hsecond hfourth
  have hevent : (∑ ω : Ω, if 1 / 2 ≤ X ω ^ 2 then μ ω else 0) =
      ((Finset.univ.filter (fun ω : Ω => 1 / 2 ≤ X ω ^ 2)).card : ℝ) / D := by
    simp only [μ, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  rw [hevent] at hsmall
  exact hsmall

end BinaryAdjacencyRank
