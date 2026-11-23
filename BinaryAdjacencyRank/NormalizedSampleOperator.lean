module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The normalized sampled-row operator has squared norm equal to the
empirical squared statistic. Its norm also controls differences of the
empirical absolute statistic, with no dimension-dependent loss. -/
theorem exists_normalized_sample_operator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ) (hN : 0 < N)
    (ℓ : Fin N → Module.Dual ℝ E) :
    ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin N),
      (∀ x : E, ‖A x‖ ^ 2 = (∑ i, (ℓ i x) ^ 2) / (N : ℝ)) ∧
      ∀ x y : E, |((∑ i, |ℓ i x|) / (N : ℝ)) - ((∑ i, |ℓ i y|) / (N : ℝ))| ≤ ‖A (x - y)‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.comp (LinearMap.pi ℓ)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin N) := ((1 / Real.sqrt (N : ℝ)) • L).toContinuousLinearMap
  have hcoord (x : E) (i : Fin N) : (A x) i = ℓ i x / Real.sqrt (N : ℝ) := by
    change (1 / Real.sqrt (N : ℝ)) * ℓ i x = _
    ring
  have hnorm (x : E) : ‖A x‖ ^ 2 = (∑ i, (ℓ i x) ^ 2) / (N : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcoord, div_pow, Real.sq_sqrt hNpos.le]
    rw [← Finset.sum_div]
  refine ⟨A, hnorm, ?_⟩
  intro x y
  let D := |((∑ i, |ℓ i x|) / (N : ℝ)) - ((∑ i, |ℓ i y|) / (N : ℝ))|
  let Q := ∑ i : Fin N, |ℓ i (x - y)|
  have hD : D * (N : ℝ) ≤ Q := by
    have heq : D * (N : ℝ) = |(∑ i, |ℓ i x|) - (∑ i, |ℓ i y|)| := by
      dsimp [D]
      rw [← sub_div, abs_div, abs_of_pos hNpos]
      field_simp
    rw [heq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin N, abs (abs (ℓ i x) - abs (ℓ i y)) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Q := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [map_sub] using abs_abs_sub_abs_le_abs_sub (ℓ i x) (ℓ i y)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hcs : Q ^ 2 ≤ (N : ℝ) * (∑ i, (ℓ i (x - y)) ^ 2) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun i => |ℓ i (x - y)|)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs, Q] using hh
  have hD₀ : 0 ≤ D := abs_nonneg _
  have hpow := pow_le_pow_left₀ (mul_nonneg hD₀ hNpos.le) hD 2
  have hn := hnorm (x - y)
  have hn' : (∑ i, (ℓ i (x - y)) ^ 2) = ‖A (x - y)‖ ^ 2 * (N : ℝ) :=
    (eq_div_iff hNpos.ne').mp hn |>.symm
  have hcross : (N : ℝ) ^ 2 * D ^ 2 ≤ (N : ℝ) ^ 2 * ‖A (x - y)‖ ^ 2 := by
    rw [hn'] at hcs
    nlinarith only [hpow, hcs]
  have hsquared := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hNpos)).mp hcross
  exact (sq_le_sq₀ hD₀ (norm_nonneg _)).mp hsquared

end BinaryAdjacencyRank
