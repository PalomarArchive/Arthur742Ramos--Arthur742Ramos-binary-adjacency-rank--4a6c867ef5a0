module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section
open scoped Classical BigOperators
open Set
namespace BinaryAdjacencyRank

/-- Finite zonotope membership from all dual support inequalities. The
box image is compact and convex; a separating functional is contradicted
by choosing each coefficient at the endpoint with its matching sign. -/
theorem exists_bounded_combination_of_dual_support {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
    (v : J → E) (K : ℝ) (hK : 0 ≤ K) (u : E)
    (hdual : ∀ f : E →L[ℝ] ℝ, f u ≤ K * (∑ j, |f (v j)|)) :
    ∃ a : J → ℝ, (∀ j, |a j| ≤ K) ∧ (∑ j, a j • v j) = u := by
  classical
  let P : Set (J → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-K) K)
  let T₀ : (J → ℝ) →ₗ[ℝ] E := ∑ j : J, (LinearMap.proj j).smulRight (v j)
  let T : (J → ℝ) →L[ℝ] E := T₀.toContinuousLinearMap
  have hT (a : J → ℝ) : T a = ∑ j, a j • v j := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', T₀, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hPcompact : IsCompact P := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hPconvex : Convex ℝ P := convex_pi (fun _ _ => convex_Icc _ _)
  have hZcompact : IsCompact (T '' P) := hPcompact.image T.continuous
  have hZconvex : Convex ℝ (T '' P) := hPconvex.linear_image T.toLinearMap
  have hu : u ∈ T '' P := by
    by_contra hnot
    obtain ⟨f, b, hleft, hright⟩ := geometric_hahn_banach_closed_point hZconvex hZcompact.isClosed hnot
    let a : J → ℝ := fun j => if 0 ≤ f (v j) then K else -K
    have ha : a ∈ P := by
      intro j hj
      change -K ≤ a j ∧ a j ≤ K
      dsimp [a]
      split_ifs <;> constructor <;> linarith only [hK]
    have hsupport : f (T a) = K * (∑ j, |f (v j)|) := by
      rw [hT, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, smul_eq_mul]
      by_cases hf : 0 ≤ f (v j)
      · simp only [a, hf, ite_true, abs_of_nonneg hf]
      · have hf' : f (v j) < 0 := lt_of_not_ge hf
        simp only [a, hf, ite_false, abs_of_neg hf']
        ring
    have hlow := hleft (T a) ⟨a, ha, rfl⟩
    have hhigh := hdual f
    rw [hsupport] at hlow
    linarith only [hlow, hhigh, hright]
  obtain ⟨a, ha, heq⟩ := hu
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact abs_le.mpr (ha j (Set.mem_univ j))
  · simpa only [hT] using heq

end BinaryAdjacencyRank
