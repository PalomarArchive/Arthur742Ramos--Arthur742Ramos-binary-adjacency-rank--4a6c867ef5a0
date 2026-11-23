module
public import BinaryAdjacencyRank.UniformSourceScales
public import BinaryAdjacencyRank.CompleteSourceReservePattern
public import BinaryAdjacencyRank.UniformCanonicalReserveData
public import BinaryAdjacencyRank.FiniteRamsey
public import BinaryAdjacencyRank.RootRankRegime
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- One choice of constants and one graph-order logarithm threshold
construct all literal source scales, the completed reserve and its physical
canonical installation under the contradiction hypotheses. -/
theorem exists_uniform_source_construction (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ b c Z₀ : ℝ, 16 ≤ C₁ ∧ 0 < b ∧ b < 1/10000 ∧
      3*b ≤ (c₀/240000)/4 ∧ 0 < c ∧ c ≤ 1/4 ∧ 0 < Z₀ ∧
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
      Z₀ ≤ Real.log N → 1 ≤ F → F^3 ≤ c^3*Real.log (Real.log N) →
      (binaryRank G:ℝ) ≤ Real.log N*F →
      (reg G:ℝ) ≤ Real.exp ((1+b/F)*Real.log (Real.log N)) →
      ∃ scales : SourceScales (reg G) (Real.log N) F c₀ C₁ b (c₀/240000),
      ∃ pattern : SourceReservePattern (reg G) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget (reg G) scales.g scales.m),
        Nonempty (CanonicalReserveData G pattern c₀ C₁ κ F) := by
  obtain ⟨C₁,ZS,hC₁,hZS,hgraph⟩ := exists_uniform_canonical_reserve_data c₀ κ hc₀ hc₀small hκ hκsmall
  obtain ⟨b,c,hb,hbsmall,hbτ,hc,hcsmall,hcτ,hcub,hscales⟩ :=
    exists_uniform_source_scales c₀ C₁ (c₀/240000) hc₀ hc₀small hC₁ (by positivity)
  obtain ⟨R₀,hlarge⟩ := eventually_atTop.mp (hscales.and eventually_exists_source_reserve_pattern)
  let Z₀ := max ZS (2*max R₀ 4)
  refine ⟨C₁,b,c,Z₀,hC₁,hb,hbsmall,hbτ,hc,hcsmall,lt_of_lt_of_le hZS (le_max_left _ _),?_⟩
  intro N instN G F hz hF hcut hrank hcontra
  let r : ℝ := reg G
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hlog4 : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    linarith only [hlog2]
  have hramsey : Real.log N ≤ 2*r :=
    (log_order_le_log_four_mul_reg G).trans (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _))
  have hzlarge : 2*max R₀ 4 ≤ Real.log N := (le_max_right ZS _).trans hz
  have hrlarge : max R₀ 4 ≤ r := by linarith only [hzlarge,hramsey]
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hrlarge
  have hr₄ : 4 ≤ r := (le_max_right _ _).trans hrlarge
  have hz₁ : 1 ≤ Real.log N := by linarith only [hzlarge,le_max_right R₀ (4:ℝ)]
  have hregpow : r ≤ (Real.log N)^(1+b/F) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hz₁)]
    apply le_of_le_of_eq hcontra
    congr 1
    ring
  have hregsquare := regular_order_square_of_contradiction_bound r (Real.log N) b F hz₁ hb.le
    (by linarith only [hbsmall]) hF hregpow
  obtain ⟨hscalesAt,hreserveAt⟩ := hlarge r hr₀
  obtain ⟨scales⟩ := hscalesAt (Real.log N) F hz₁ hF hcut hcontra hramsey
  have htlo : Real.exp ((49/100:ℝ)*Real.log r) ≤ ((scales.g*scales.m:ℕ):ℝ) :=
    scales.packet_lower.trans (by exact_mod_cast scales.m_le_t)
  obtain ⟨pattern⟩ := hreserveAt (scales.g*scales.m) (scales.g*scales.ell)
    (sourceCorrectionBudget r scales.g scales.m) scales.t_even htlo scales.controller_upper
    scales.correction_upper scales.ordinary_large.le (Nat.le_ceil _)
  have hmain : ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) ≤ 3*r := by
    simpa only [Nat.add_comm] using scales.full_main_upper
  obtain ⟨data⟩ := hgraph N G F ((le_max_left ZS _).trans hz) hF scales.F_log_z hrank hregsquare
    r (scales.g*scales.m) (scales.g*scales.ell) (sourceCorrectionBudget r scales.g scales.m)
    pattern b hr₄ scales.ordinary_large.le hmain hbsmall.le scales.z_lower
  exact ⟨scales,pattern,⟨data⟩⟩
end BinaryAdjacencyRank
