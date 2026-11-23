module

public import BinaryAdjacencyRank.MatchingSmallBall
public import BinaryAdjacencyRank.MatchingSubgaussian
public import BinaryAdjacencyRank.MatchingBalancedSigns

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A single finite probability law on actual balanced sign vectors has
both the uniform small-ball bound and the uniform sub-Gaussian MGF for
every unit vector orthogonal to the constant vector. -/
theorem exists_matching_sign_law (n : ℕ) (hn : 0 < n) :
    ∃ (μ : (Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2)) → ℝ)
      (v : (Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2)) → (Fin n × ZMod 2) → ℝ),
      (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω) = 1 ∧
      (∀ ω i, v ω i = 1 ∨ v ω i = -1) ∧ (∀ ω, (∑ i, v ω i) = 0) ∧
      ∀ y : Fin n × ZMod 2 → ℝ, (∑ i, y i ^ 2) = 1 → (∑ i, y i) = 0 →
        ((1 / 48 : ℝ) ≤ ∑ ω, if 1 / 2 ≤ (∑ i, v ω i * y i) ^ 2 then μ ω else 0) ∧
        (∀ t : ℝ, (∑ ω, μ ω * Real.exp (t * (∑ i, v ω i * y i))) ≤ Real.exp (t ^ 2)) := by
  let I := Fin n × ZMod 2
  let Ω := Equiv.Perm I × (Fin n → ZMod 2)
  let D : ℝ := (Fintype.card (Equiv.Perm I) : ℝ) * (2 : ℝ) ^ n
  let μ : Ω → ℝ := fun _ => 1 / D
  have hD : 0 < D := by
    dsimp [D]
    have hh : (0 : ℝ) < Fintype.card (Equiv.Perm I) := by exact_mod_cast Fintype.card_pos
    positivity
  have hcard : (Fintype.card Ω : ℝ) = D := by
    simp only [Ω, D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmass : (∑ ω : Ω, μ ω) = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  choose v hv using (fun ω : Ω => exists_oriented_matching_balanced_signs n ω.1 ω.2)
  refine ⟨μ, v, (by intro ω; dsimp [μ]; positivity), hmass,
    (fun ω => (hv ω).1), (fun ω => (hv ω).2.1), ?_⟩
  intro y hy hzero
  have hrepr (ω : Ω) : (∑ i, v ω i * y i) =
      ∑ i : Fin n, (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i) := (hv ω).2.2 y
  constructor
  · have hh := oriented_matching_small_ball n hn y hy hzero
    have hevent : (∑ ω : Ω, if 1 / 2 ≤ (∑ i, v ω i * y i) ^ 2 then μ ω else 0) =
        ((Finset.univ.filter (fun ω : Ω => 1 / 2 ≤
          (∑ i : Fin n, (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)) ^ 2)).card : ℝ) / D := by
      simp_rw [hrepr]
      simp only [μ, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hevent]
    exact hh
  · intro t
    have heq : (∑ ω : Ω, μ ω * Real.exp (t * (∑ i, v ω i * y i))) =
        (∑ σ : Equiv.Perm I, ∑ ξ : Fin n → ZMod 2,
          Real.exp (t * (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ξ i)))) / D := by
      simp_rw [hrepr]
      simp only [μ, one_div_mul_eq_div, ← Finset.sum_div]
      rw [Fintype.sum_prod_type]
    rw [heq]
    exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using oriented_matching_exponential_sum_le n y hy t)

end BinaryAdjacencyRank
