module
public import BinaryAdjacencyRank.UniformSourceConstruction
public import BinaryAdjacencyRank.CanonicalSourceAssembly
public import BinaryAdjacencyRank.Corollaries
public import BinaryAdjacencyRank.MinimumRankUniformTransfer
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The construction supplies absolute positive constants at most one,
with the threshold preceding all choices of graph and rank factor. -/
theorem exists_small_uniform_binary_rank_constants :
    ∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ UniformBound binaryRank b c := by
  obtain ⟨C₁,b,c,Z,hC₁,hb,hbsmall,hbτ,hc,hcsmall,hZ,hconstruct⟩ :=
    exists_uniform_source_construction (1/100) (1/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (eventually_canonical_source_regular_extraction
    (1/100) C₁ b (1/100000) (by norm_num) (by norm_num) hC₁ hbsmall.le hbτ (by norm_num))
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hlog.eventually (eventually_ge_atTop (max Z (max 2 (2*(R₀:ℝ))))))
  refine ⟨b,c,hb,by linarith only [hbsmall],hc,by linarith only [hcsmall],N₀,?_⟩
  intro N hN G hcut
  have hzlarge := hN₀ N hN
  have hz : 2 ≤ Real.log N := (le_max_left _ _).trans ((le_max_right _ _).trans hzlarge)
  have hzpos : 0 < Real.log N := by linarith only [hz]
  have hNpos : 0 < N := by
    by_contra hn
    have hn₀ : N=0 := by omega
    subst N
    norm_num at hz
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let F := rankFactor N (binaryRank G)
  have hF : 1 ≤ F := one_le_rankFactor _ _
  have hrank : (binaryRank G:ℝ) ≤ Real.log N*F := by
    have hh : (binaryRank G:ℝ)/Real.log N ≤ F := le_max_right _ _
    have hm := (div_le_iff₀ hzpos).mp hh
    nlinarith only [hm]
  have hcube := cubic_regime_of_root_cutoff F c (Real.log N)
    (zero_le_one.trans hF) hc.le (by linarith only [hz]) hcut
  by_contra hn
  have hcontra : (reg G:ℝ) ≤ (Real.log N)^(1+b/F) := le_of_not_gt hn
  have hexp : (reg G:ℝ) ≤ Real.exp ((1+b/F)*Real.log (Real.log N)) := by
    rw [Real.rpow_def_of_pos hzpos] at hcontra
    convert hcontra using 1 <;> congr 1 <;> ring
  obtain ⟨scales,pattern,⟨data⟩⟩ := hconstruct N G F ((le_max_left _ _).trans hzlarge)
    hF hcube hrank hexp
  have hR : R₀ ≤ reg G := by
    have hzR : 2*(R₀:ℝ) ≤ Real.log N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hzlarge)
    have hh : (R₀:ℝ) ≤ (reg G:ℝ) := by linarith only [hzR,scales.z_upper]
    exact_mod_cast hh
  have hregSquare := regular_order_square_of_contradiction_bound (reg G) (Real.log N) b F
    (by linarith only [hz]) hb.le (by linarith only [hbsmall]) hF hcontra
  have hout := hR₀ (reg G) hR N G F scales pattern data hrank hregSquare
  have hc : ((scales.g*scales.ell:ℕ):ℝ) ≤ (reg G:ℝ) := by exact_mod_cast hout
  exact not_lt_of_ge hc scales.ordinary_large

/-- Theorem 1, with the manuscript's strict regular-order conclusion. -/
theorem uniform_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound binaryRank b c := by
  obtain ⟨b,c,hb,hb₁,hc,hc₁,h⟩ := exists_small_uniform_binary_rank_constants
  exact ⟨b,c,hb,hc,h⟩

/-- Corollary 2(i), for every fixed positive logarithmic rank constant. -/
theorem fixed_binary_rank_bound :
    ∃ b : ℝ, 0 < b ∧ ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (binaryRank G : ℝ) ≤ C * Real.log N →
          (Real.log N) ^ (1 + b / max 1 C) ≤ (reg G : ℝ) := by
  obtain ⟨b,c,hb,hc,h⟩ := uniform_binary_rank_bound
  exact ⟨b,hb,fixed_rank_bound_of_uniform b c hb hc h⟩

/-- Corollary 2(ii), at the cubic-root logarithmic cutoff. -/
theorem critical_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound binaryRank b c ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (binaryRank G : ℝ) ≤ c * Real.log N *
          (Real.log (Real.log N)) ^ (1 / 3 : ℝ) →
        Real.log N * Real.exp ((b / c) *
          (Real.log (Real.log N)) ^ (2 / 3 : ℝ)) ≤ (reg G : ℝ) := by
  obtain ⟨b,c,hb,hc,h⟩ := uniform_binary_rank_bound
  exact ⟨b,c,hb,hc,h,critical_rank_bound_of_uniform b c hb hc h⟩

/-- Corollary 8, for the diagonal-minimized binary rank. -/
theorem uniform_minimum_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound minimumBinaryRank b c := by
  obtain ⟨b,c,hb,hb₁,hc,hc₁,h⟩ := exists_small_uniform_binary_rank_constants
  exact ⟨b/4,c/4,by positivity,by positivity,minimum_rank_bound_of_uniform b c hb hb₁ hc hc₁ h⟩
end BinaryAdjacencyRank
