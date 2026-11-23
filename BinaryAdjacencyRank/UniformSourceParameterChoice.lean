module
public import BinaryAdjacencyRank.UniformSourcePositionCounts
public import BinaryAdjacencyRank.UniformSourceSpectralScales
public import BinaryAdjacencyRank.SourceMixingDecay
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- One choice of the manuscript's absolute small constants and one
regular-order threshold give all rounded positions and spectral lower
scales, uniformly over every graph-order logarithm and allowed rank factor. -/
theorem exists_uniform_source_parameter_choice (c₀ C τ A : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1/10) (hC : 16 ≤ C) (hτ : 0 < τ) (hA : 1 ≤ A) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 ∧
      ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ z → 1 ≤ F →
        F^3 ≤ c^3*Real.log z → r ≤ Real.exp ((1+b/F)*Real.log z) → z ≤ A*r →
        let a := min (z/r) (1/10 : ℝ)
        let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
        let g := ⌊2*r/(ell : ℝ)⌋₊
        ∃ m : ℕ, 0 < ell ∧ 0 < g ∧ 0 < m ∧ Even m ∧
          |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
          Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧ (ell : ℝ) ≤ r/100 ∧
          r < ((g*ell : ℕ) : ℝ) ∧ ((g*ell : ℕ) : ℝ) ≤ 2*r ∧
          (g : ℝ) ≤ Real.exp ((4/100 : ℝ)*Real.log r) ∧
          Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) ∧
          ((g*m : ℕ) : ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) ∧
          ((⌈((g*m : ℕ) : ℝ)*(Real.log r)^2⌉₊ : ℕ) : ℝ) ≤ Real.exp ((56/100 : ℝ)*Real.log r) ∧
          F^3 ≤ Real.log r ∧ (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a ∧
          a*r ≤ z ∧ z ≤ (10*A)*a*r ∧
          Real.exp ((99/100 : ℝ)*Real.log r) ≤ z ∧
          Real.exp ((94/100 : ℝ)*Real.log r) ≤ (c₀/F)*z*Real.exp (-C*F^2) ∧
          Real.exp ((98/100 : ℝ)*Real.log r) ≤ (c₀/F)*r ∧
          2*C*F^2 ≤ τ*Real.log r/(4*F) := by
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hC
  obtain ⟨b,c,hb,hb₁,hbτ,hc,hc₁,hcτ,hcub⟩ := exists_source_small_constants τ C hτ hCpos
  refine ⟨b,c,hb,hb₁,hbτ,hc,hc₁,hcτ,hcub,?_⟩
  filter_upwards [eventually_uniform_source_position_counts C b hCpos.le hb₁.le,
    eventually_source_spectral_lower_scales c₀ C b hc₀ hc₀₁ hC hb.le hb₁.le,
    eventually_ge_atTop (max 2 A)] with r hpos hspec hr
  intro z F hz hF hcut hrank hramsey
  dsimp only
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := by linarith only [hr₂]
  have hrpos : 0 < r := by linarith only [hr₂]
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hrA : A ≤ r := (le_max_right _ _).trans hr
  have hL := Real.log_nonneg hr₁
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  obtain ⟨_,hcut'⟩ := contradiction_cubic_scale_transfer r z F c A hr₁ hz hApos hrA hc.le hcut hramsey
  have hcube : F^3 ≤ Real.log r := by
    have hh := mul_le_mul_of_nonneg_right hcub hL
    exact hcut'.trans (by nlinarith only [hh])
  obtain ⟨hlog,_,_⟩ := contradiction_log_scale_bounds r z F b A hr₁ hz hF hb.le hApos hrank hramsey
  have hbF : b ≤ F := (by linarith only [hb₁] : b ≤ 1).trans hF
  have hquot : b/F ≤ b := by
    apply (div_le_iff₀ hFpos).mpr
    nlinarith only [hb,hF]
  have hzlower := contradiction_order_lower_scale r z F b hr₁ hz hF hb.le hbF hlog
  have hzlower' : Real.exp ((1-b)*Real.log r) ≤ z := by
    apply (Real.exp_le_exp.mpr ?_).trans hzlower
    have hh := mul_le_mul_of_nonneg_right hquot hL
    nlinarith only [hh]
  have halower := contradiction_density_parameter_lower r z F b hr₁ hz hF hb.le hbF hlog
  have halower' : (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ min (z/r) (1/10 : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) halower
    have hh := mul_le_mul_of_nonneg_right hquot hL
    nlinarith only [hh]
  obtain ⟨m,hell,hg,hm,heven,hround,helllo,hellup,hhlo,hhup,hgup,hmlo,hmup,htup,hMup⟩ :=
    hpos F (min (z/r) (1/10 : ℝ)) hF hcube halower' (min_le_right _ _)
  obtain ⟨_,_,har,hzupper⟩ := density_parameter_scale_comparison z r A
    (zero_lt_one.trans_le hz) hrpos hA hramsey
  obtain ⟨hzspec,hθspec,hgapspec⟩ := hspec z F hF hcube hzlower'
  have hquad := source_quadratic_decay_budget F (Real.log r) C c τ hFpos hCpos.le hc.le hL hcut' hcτ
  exact ⟨m,hell,hg,hm,heven,hround,helllo,hellup,hhlo,hhup,hgup,hmlo,hmup,htup,hMup,
    hcube,halower,har,hzupper,hzspec,hθspec,hgapspec,hquad⟩
end BinaryAdjacencyRank
