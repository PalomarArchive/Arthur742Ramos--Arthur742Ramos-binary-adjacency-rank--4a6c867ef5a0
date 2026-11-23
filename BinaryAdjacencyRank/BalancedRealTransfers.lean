module

public import BinaryAdjacencyRank.ZonotopeBall
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The balanced frame supplies bounded real transfer coefficients for
every zero-sum target with bounded coordinates. The support radius and
all capacity inequalities are explicit finite hypotheses. -/
theorem exists_real_balanced_transfer_coefficients (t J : ℕ)
    (v : Fin J → Fin t → ℝ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (c K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hframe : ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
      c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i|)
    (hradius : M * Real.sqrt (t : ℝ) ≤ K * c * J)
    (u : Fin t → ℝ) (hzero : (∑ i, u i) = 0) (hu : ∀ i, |u i| ≤ M) :
    ∃ a : Fin J → ℝ, (∀ j, |a j| ≤ K) ∧ ∀ i, (∑ j, a j * v j i) = u i := by
  let sumL : EuclideanSpace ℝ (Fin t) →ₗ[ℝ] ℝ :=
    ∑ i : Fin t, (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).toLinearMap
  have hsumL (x : EuclideanSpace ℝ (Fin t)) : sumL x = ∑ i, x.ofLp i := by
    simp only [sumL, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_coe]
    rfl
  let E := sumL.ker
  let V : Fin J → E := fun j => ⟨WithLp.toLp 2 (v j), by
    apply LinearMap.mem_ker.mpr
    rw [hsumL]
    exact hbalance j⟩
  let U : E := ⟨WithLp.toLp 2 u, by
    apply LinearMap.mem_ker.mpr
    rw [hsumL]
    exact hzero⟩
  have hcoordV (j : Fin J) (i : Fin t) : (V j).val.ofLp i = v j i := rfl
  have hinner (j : Fin J) (y : E) : inner ℝ (V j) y = ∑ i, v j i * y.val.ofLp i := by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [RCLike.inner_apply, hcoordV, mul_comm]
  have hzeroE (y : E) : (∑ i, y.val.ofLp i) = 0 := by
    have hh := y.property
    change sumL y.val = 0 at hh
    rwa [hsumL] at hh
  have hnormE (y : E) : Real.sqrt (∑ i, y.val.ofLp i ^ 2) = ‖y‖ := by
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hsupport (y : E) : (M * Real.sqrt (t : ℝ)) * ‖y‖ ≤ K * (∑ j, abs (inner ℝ (V j) y)) := by
    have hh := hframe y.val.ofLp (hzeroE y)
    rw [hnormE] at hh
    calc
      _ ≤ (K * c * J) * ‖y‖ := mul_le_mul_of_nonneg_right hradius (norm_nonneg _)
      _ = K * (c * J * ‖y‖) := by ring
      _ ≤ _ := by
        simp_rw [hinner]
        exact mul_le_mul_of_nonneg_left hh hK
  have hUnorm : ‖U‖ ^ 2 = ∑ i, u i ^ 2 := EuclideanSpace.real_norm_sq_eq U.val
  have htarget : ‖U‖ ≤ M * Real.sqrt (t : ℝ) := by
    have hpoint (i : Fin t) : u i ^ 2 ≤ M ^ 2 := by
      have hh := (sq_le_sq₀ (abs_nonneg (u i)) hM).mpr (hu i)
      simpa only [sq_abs] using hh
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) => hpoint i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).mp
    rw [hUnorm, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t)]
    nlinarith only [hh]
  obtain ⟨a, ha, heq⟩ := exists_bounded_combination_of_norm_support V K
    (M * Real.sqrt (t : ℝ)) hK hsupport U htarget
  refine ⟨a, ha, ?_⟩
  intro i
  let F : E →ₗ[ℝ] ℝ := (LinearMap.proj i).comp
    ((WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).toLinearMap.comp E.subtype)
  have hF (x : E) : F x = x.val.ofLp i := rfl
  have hh := congrArg F heq
  rw [map_sum] at hh
  simp only [map_sum, map_smul, smul_eq_mul, hF, hcoordV] at hh
  exact hh

end BinaryAdjacencyRank
