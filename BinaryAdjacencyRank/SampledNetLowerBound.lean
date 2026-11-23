module

public import BinaryAdjacencyRank.OperatorNetExtension
public import BinaryAdjacencyRank.NormalizedSampleOperator

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Deterministic extension of the two empirical net estimates. The
normalization and Cauchy-Schwarz preserve an absolute lower constant on the
whole space, with no loss depending on its dimension. -/
theorem sampled_net_absolute_lower_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let L : ℝ := 16 * (Real.log (3 * Real.exp 1) + 1)
    let ε : ℝ := 1 / (1536 * (Real.sqrt L + 1))
    ∀ (S : Finset E),
      (∀ x : E, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε) →
    ∀ (N : ℕ), 0 < N → ∀ (ℓ : Fin N → Module.Dual ℝ E),
      (∀ y ∈ S, (N : ℝ) / 384 < ∑ i, |ℓ i y|) →
      (∀ y ∈ S, (∑ i, (ℓ i y) ^ 2) < L * N) →
    ∀ x : E, (1 / 768 : ℝ) * N * ‖x‖ ≤ ∑ i, |ℓ i x| := by
  dsimp only
  let L : ℝ := 16 * (Real.log (3 * Real.exp 1) + 1)
  let M := Real.sqrt L
  let ε : ℝ := 1 / (1536 * (M + 1))
  intro S hnet N hN ℓ hlower hupper
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (3 * Real.exp 1) := by
    have hh : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    exact Real.log_nonneg (by linarith only [hh])
  have hL : 0 < L := by dsimp [L]; linarith only [hlog]
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = L := Real.sq_sqrt hL.le
  have hden : 0 < 1536 * (M + 1) := by positivity
  have hε : 0 < ε := div_pos (by norm_num) hden
  have hεhalf : ε ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [hM]
  have hcost : M * ε ≤ 1 / 1536 := by
    change M * (1 / (1536 * (M + 1))) ≤ 1 / 1536
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have herror : M * ε / (1 - ε) ≤ 1 / 768 := by
    apply (div_le_iff₀ (by linarith only [hεhalf] : 0 < 1 - ε)).mpr
    linarith only [hcost, hεhalf]
  obtain ⟨A, hnorm, hvariation⟩ := exists_normalized_sample_operator N hN ℓ
  let p : E → ℝ := fun x => (∑ i, |ℓ i x|) / (N : ℝ)
  have hA : ∀ y ∈ S, ‖A y‖ ≤ M := by
    intro y hy
    have hh : ‖A y‖ ^ 2 ≤ L := by
      rw [hnorm]
      exact (div_le_iff₀ hNpos).mpr (hupper y hy).le
    apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    rwa [hMsq]
  have hp : ∀ y ∈ S, (1 / 384 : ℝ) ≤ p y := by
    intro y hy
    apply (le_div_iff₀ hNpos).mpr
    linarith only [hlower y hy]
  have hsphere : ∀ x : E, ‖x‖ = 1 → (1 / 768 : ℝ) ≤ p x := by
    intro x hx
    have hh := sphere_statistic_lower_of_net A p S ε M (1 / 384)
      hε.le (by linarith only [hεhalf]) hM hnet hA hp hvariation x hx
    linarith only [hh, herror]
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u := (‖x‖⁻¹ : ℝ) • x
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm), inv_mul_cancel₀ hxnorm.ne']
    have hh := (le_div_iff₀ hNpos).mp (hsphere u hu)
    have hsum : (∑ i, |ℓ i u|) = ‖x‖⁻¹ * (∑ i, |ℓ i x|) := by
      simp only [u, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxnorm),
        Finset.mul_sum]
    change (1 / 768 : ℝ) * N ≤ ∑ i, |ℓ i u| at hh
    rw [hsum] at hh
    have hmul := mul_le_mul_of_nonneg_right hh hxnorm.le
    have heq : (‖x‖⁻¹ * (∑ i, |ℓ i x|)) * ‖x‖ = ∑ i, |ℓ i x| := by field_simp
    rw [heq] at hmul
    exact hmul

end BinaryAdjacencyRank
