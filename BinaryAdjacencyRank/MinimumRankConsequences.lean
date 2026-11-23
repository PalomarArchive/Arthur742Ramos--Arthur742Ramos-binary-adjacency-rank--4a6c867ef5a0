module
public import BinaryAdjacencyRank.MainTheorems
public section
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The fixed-rank deduction retains the strict inequality for any rank invariant. -/
theorem fixed_rank_strict_bound_of_uniform
    (rank : {N : ℕ} → SimpleGraph (Fin N) → ℕ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : UniformBound rank b c) :
    ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (rank G : ℝ) ≤ C * Real.log N →
          (Real.log N) ^ (1 + b / max 1 C) < (reg G : ℝ) := by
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
  have hr : rankFactor N (rank G) ≤ max 1 C := by
    apply max_le (le_max_left _ _)
    exact ((div_le_iff₀ hzpos).mpr hd).trans (le_max_right _ _)
  have hcut : max 1 C ≤ c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) := by
    have hp := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hp
  have hout := hN₀ N ((le_max_left _ _).trans hN) G (hr.trans hcut)
  have hexp : b / max 1 C ≤ b / rankFactor N (rank G) :=
    div_le_div_of_nonneg_left hb.le (lt_of_lt_of_le zero_lt_one (one_le_rankFactor _ _)) hr
  exact (Real.rpow_le_rpow_of_exponent_le hz (add_le_add_right hexp 1)).trans_lt hout


/-- The critical-rank deduction also retains the strict inequality. -/
theorem critical_rank_strict_bound_of_uniform
    (rank : {N : ℕ} → SimpleGraph (Fin N) → ℕ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : UniformBound rank b c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
      (rank G : ℝ) ≤ c * Real.log N *
        (Real.log (Real.log N)) ^ (1 / 3 : ℝ) →
      Real.log N * Real.exp ((b / c) *
        (Real.log (Real.log N)) ^ (2 / 3 : ℝ)) < (reg G : ℝ) := by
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
  have hcut : rankFactor N (rank G) ≤
      c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) := by
    apply max_le hcut₁
    apply (div_le_iff₀ hzpos).mpr
    nlinarith
  have hF : 0 < rankFactor N (rank G) :=
    zero_lt_one.trans_le (one_le_rankFactor _ _)
  have hmain := hN₀ N ((le_max_left _ _).trans hN) G hcut
  exact (critical_expression_le_power (Real.log N) b c _ hz hb.le hc hF hcut).trans_lt hmain

/-- Both particular conclusions of Corollary 8 use the same absolute
constants as its uniform assertion, and retain their strict inequalities. -/
theorem minimum_binary_rank_consequences :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound minimumBinaryRank b c ∧
      (∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
        ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
          (minimumBinaryRank G:ℝ) ≤ C*Real.log N →
          (Real.log N)^(1+b/max 1 C) < (reg G:ℝ)) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (minimumBinaryRank G:ℝ) ≤ c*Real.log N*(Real.log (Real.log N))^(1/3:ℝ) →
        Real.log N*Real.exp ((b/c)*(Real.log (Real.log N))^(2/3:ℝ)) < (reg G:ℝ) := by
  obtain ⟨b,c,hb,hc,h⟩ := uniform_minimum_binary_rank_bound
  exact ⟨b,c,hb,hc,h,fixed_rank_strict_bound_of_uniform minimumBinaryRank b c hb hc h,
    critical_rank_strict_bound_of_uniform minimumBinaryRank b c hb hc h⟩
end BinaryAdjacencyRank
