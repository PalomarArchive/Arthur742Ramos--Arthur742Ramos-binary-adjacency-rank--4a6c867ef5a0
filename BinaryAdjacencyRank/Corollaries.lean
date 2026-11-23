module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section
open Filter
namespace BinaryAdjacencyRank

/-- Corollary 2(i) follows from the uniform theorem, with the same exponent
constant. This lemma explicitly assumes the uniform bound; it does not assert
that the main theorem has already been proved. -/
theorem fixed_rank_bound_of_uniform (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : UniformBound binaryRank b c) :
    ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (binaryRank G : ℝ) ≤ C * Real.log N →
          (Real.log N) ^ (1 + b / max 1 C) ≤ (reg G : ℝ) := by
  intro C _
  obtain ⟨N₀, hN₀⟩ := h
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ =>
      (Real.log (Real.log (N : ℝ))) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (Real.tendsto_log_atTop.comp hlog)
  obtain ⟨N₁, hN₁⟩ := (hpow.eventually_ge_atTop (max 1 C / c)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hlog.eventually_ge_atTop 1).exists_forall_of_atTop
  refine ⟨max N₀ (max N₁ N₂), fun N hN G hd => ?_⟩
  have hz : 1 ≤ Real.log N := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hzpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hz
  have hr : rankFactor N (binaryRank G) ≤ max 1 C := by
    apply max_le (le_max_left _ _)
    exact ((div_le_iff₀ hzpos).mpr hd).trans (le_max_right _ _)
  have hcut : max 1 C ≤ c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) := by
    have hp := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hp
  have hout := hN₀ N ((le_max_left _ _).trans hN) G (hr.trans hcut)
  have hexp : b / max 1 C ≤ b / rankFactor N (binaryRank G) :=
    div_le_div_of_nonneg_left hb.le (lt_of_lt_of_le zero_lt_one (one_le_rankFactor _ _)) hr
  exact (Real.rpow_le_rpow_of_exponent_le hz (add_le_add_right hexp 1)).trans hout.le

/-- The real-power comparison behind Corollary 2(ii), with every positivity
condition explicit. -/
theorem critical_expression_le_power (z b c F : ℝ) (hz : 1 < z)
    (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (hcut : F ≤ c * (Real.log z) ^ (1 / 3 : ℝ)) :
    z * Real.exp ((b / c) * (Real.log z) ^ (2 / 3 : ℝ)) ≤ z ^ (1 + b / F) := by
  have hzpos : 0 < z := zero_lt_one.trans hz
  have hl : 0 < Real.log z := Real.log_pos hz
  have hp : (Real.log z) ^ (1 / 3 : ℝ) * (Real.log z) ^ (2 / 3 : ℝ) = Real.log z := by
    rw [← Real.rpow_add hl]
    norm_num
  have hq : 0 ≤ b / c * (Real.log z) ^ (2 / 3 : ℝ) := by positivity
  have hm : F * (b / c * (Real.log z) ^ (2 / 3 : ℝ)) ≤ b * Real.log z := by
    calc
      _ ≤ (c * (Real.log z) ^ (1 / 3 : ℝ)) *
          (b / c * (Real.log z) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hcut hq
      _ = b * ((Real.log z) ^ (1 / 3 : ℝ) * (Real.log z) ^ (2 / 3 : ℝ)) := by field_simp
      _ = b * Real.log z := by rw [hp]
  have hexp : b / c * (Real.log z) ^ (2 / 3 : ℝ) ≤ Real.log z * (b / F) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hF).mpr (by nlinarith :
      (b / c * (Real.log z) ^ (2 / 3 : ℝ)) * F ≤ Real.log z * b)
  rw [Real.rpow_add hzpos, Real.rpow_one, Real.rpow_def_of_pos hzpos]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hzpos.le

/-- Corollary 2(ii) follows from the uniform theorem with the same constants.
The rank cutoff eventually exceeds one, so the maximum in `rankFactor` is
handled rather than silently omitted. -/
theorem critical_rank_bound_of_uniform (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : UniformBound binaryRank b c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
      (binaryRank G : ℝ) ≤ c * Real.log N *
        (Real.log (Real.log N)) ^ (1 / 3 : ℝ) →
      Real.log N * Real.exp ((b / c) *
        (Real.log (Real.log N)) ^ (2 / 3 : ℝ)) ≤ (reg G : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := h
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ =>
      (Real.log (Real.log (N : ℝ))) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (Real.tendsto_log_atTop.comp hlog)
  obtain ⟨N₁, hN₁⟩ := (hpow.eventually_ge_atTop (1 / c)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hlog.eventually_ge_atTop 2).exists_forall_of_atTop
  refine ⟨max N₀ (max N₁ N₂), fun N hN G hd => ?_⟩
  have hz : 1 < Real.log N := by
    have hz₂ := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    linarith
  have hzpos : 0 < Real.log N := zero_lt_one.trans hz
  have hcut₁ : 1 ≤ c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) := by
    have hp := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hp
  have hcut : rankFactor N (binaryRank G) ≤
      c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) := by
    apply max_le hcut₁
    apply (div_le_iff₀ hzpos).mpr
    nlinarith
  have hF : 0 < rankFactor N (binaryRank G) :=
    zero_lt_one.trans_le (one_le_rankFactor _ _)
  have hmain := hN₀ N ((le_max_left _ _).trans hN) G hcut
  exact (critical_expression_le_power (Real.log N) b c _ hz hb.le hc hF hcut).trans hmain.le

end BinaryAdjacencyRank
