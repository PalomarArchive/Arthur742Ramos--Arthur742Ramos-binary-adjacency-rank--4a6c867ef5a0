module

public import BinaryAdjacencyRank.MatchingGeometry
public import BinaryAdjacencyRank.RademacherMGF
public import BinaryAdjacencyRank.FiniteSubgaussianTail

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The matching-and-orientation construction has a uniform sub-Gaussian
MGF on the unit sphere. Its variance cost is independent of the dimension. -/
theorem oriented_matching_exponential_sum_le (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (t : ℝ) :
    (∑ σ : Equiv.Perm (Fin n × ZMod 2), ∑ ε : Fin n → ZMod 2,
      Real.exp (t * (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)))) ≤
      ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n) * Real.exp (t ^ 2) := by
  have hpoint (σ : Equiv.Perm (Fin n × ZMod 2)) :=
    rademacher_exponential_sum_le_variance_two n (fun i => y (σ (i, 0)) - y (σ (i, 1)))
      (by simpa only [hy, mul_one] using matching_difference_squared_sum_le n y σ) t
  have hh := Finset.sum_le_sum
    (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n × ZMod 2)))) => hpoint σ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  nlinarith only [hh]

/-- The physical random-matching law has the uniform two-sided tail
2 exp(-ε²/4). Every permutation and orientation is counted with multiplicity. -/
theorem oriented_matching_abs_tail (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter (fun ω : Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2) =>
      ε ≤ |∑ i : Fin n, (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)|)).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n) ≤
      2 * Real.exp (-ε ^ 2 / 4) := by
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
  have hmgf (t : ℝ) : (∑ ω : Ω, μ ω * Real.exp (t * X ω)) ≤ Real.exp (t ^ 2) := by
    calc
      _ = (∑ σ : Equiv.Perm I, ∑ ξ : Fin n → ZMod 2,
          Real.exp (t * (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ξ i)))) / D := by
        simp only [μ, X, one_div_mul_eq_div, ← Finset.sum_div]
        rw [Fintype.sum_prod_type]
      _ ≤ _ := (div_le_iff₀ hD).mpr
        (by simpa only [mul_comm] using oriented_matching_exponential_sum_le n y hy t)
  have hh := finite_subgaussian_abs_tail μ X (by intro ω; dsimp [μ]; positivity) hmgf ε hε
  have hevent : (∑ ω : Ω, if ε ≤ |X ω| then μ ω else 0) =
      ((Finset.univ.filter (fun ω : Ω => ε ≤ |X ω|)).card : ℝ) / D := by
    simp only [μ, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hevent] at hh
  exact hh

end BinaryAdjacencyRank
