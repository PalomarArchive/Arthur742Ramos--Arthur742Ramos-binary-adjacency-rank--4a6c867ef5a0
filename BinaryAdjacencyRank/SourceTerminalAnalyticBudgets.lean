module
public import BinaryAdjacencyRank.SourceScales
public import BinaryAdjacencyRank.UniformFrozenTableEntropy
public import BinaryAdjacencyRank.UniformSourceSpectralScales
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Literal source scales and the common trace energy discharge the
remaining analytic hypotheses of actual terminal packet replacement. -/
theorem eventually_source_terminal_analytic_budgets (c C b τ A : ℝ)
    (hc : 0 < c) (hcsmall : c ≤ 1/10) (hC : 16 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ r : ℝ in atTop, ∀ (z F : ℝ) (scales : SourceScales r z F c C b τ)
      (s E d : ℝ), 0 ≤ s → s ≤ 136*(r*Real.log r/z) →
      0 ≤ E → (E+Real.log r)/(c/F) ≤ (1/10000:ℝ)*scales.ell → d ≤ z*F →
    let θ := sourceFourierScale c C z F
    E ≤ θ/16 ∧ 128 ≤ θ ∧ 4 ≤ scales.ell ∧ (scales.m:ℝ) ≤ θ/64 ∧
      d ≤ θ*scales.ell/64 ∧ Real.log (scales.ell:ℝ) ≤ θ/32 ∧ θ ≤ (1/16:ℝ)*z ∧
      Real.exp (E-((c/F)/4)*((scales.ell-scales.ell/2:ℕ):ℝ)) ≤ 1/2 ∧
      (scales.ell:ℝ)*Real.log (scales.m+1:ℕ)+
        (scales.ell:ℝ)*(A*(s+Real.log r)^2)*Real.log 2 ≤ θ/32 := by
  filter_upwards [eventually_uniform_source_logarithmic_budgets c 1 hc (by norm_num),
    eventually_constant_power_margin 128 0 (94/100) (by norm_num),
    eventually_constant_power_margin 4 0 (97/100) (by norm_num),
    eventually_uniform_power_comparison (51/100) (94/100) (1/64) (by norm_num) (by norm_num),
    eventually_source_dimension_product_budget c C (1/64) hc (by linarith only [hC]) (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num),
    eventually_uniform_power_comparison (1/100) (94/100) (1/32) (by norm_num) (by norm_num),
    eventually_source_frozen_table_entropy c C A 136 hc (by linarith only [hC]) hA (by norm_num),
    eventually_ge_atTop (2:ℝ)] with r hratio h128 h4 hmθ hdθ hpoly hlogθ hentropy hr2
  intro z F scales s E d hs₀ hs hE₀ hE hd
  dsimp only
  let θ := sourceFourierScale c C z F
  let lam := c/F
  have hF : 0 < F := zero_lt_one.trans_le scales.F_ge_one
  have hz : 0 < z := zero_lt_one.trans_le scales.z_ge_one
  have hL : 0 < Real.log r := zero_lt_one.trans_le scales.log_r_ge_one
  have hlam : 0 < lam := div_pos hc hF
  have hlam₁ : lam ≤ 1 := by
    apply (div_le_iff₀ hF).mpr
    linarith only [hcsmall,scales.F_ge_one]
  have hCF : 16 ≤ C*F^2 := by
    have hF₂ : (1:ℝ) ≤ F^2 := one_le_pow₀ scales.F_ge_one
    have hh := mul_le_mul_of_nonneg_left hF₂ (show 0 ≤ C by linarith only [hC])
    nlinarith only [hh,hC]
  have hexp₁ : Real.exp (-C*F^2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hCF])
  have hFlog : F ≤ Real.log r := (le_self_pow₀ scales.F_ge_one (by decide : (3:ℕ)≠0)).trans scales.F_log_r
  have hgroup : (scales.ell:ℝ) ≤ (sourceDensity r z)^4*r*Real.exp (-C*F^2)^2/(Real.log r)^8 := by
    have he : Real.exp (-C*F^2)^2=Real.exp (-2*C*F^2) := by
      rw [pow_two,← Real.exp_add]; congr 1; ring
    rw [he]
    exact scales.group_floor_upper
  have hrat := (hratio (sourceDensity r z) z F (Real.exp (-C*F^2)) scales.ell
    scales.density_pos (scales.density_upper.trans (by norm_num)) hz hF hFlog
    (Real.exp_pos _) hexp₁ scales.density_order_lower (Nat.cast_nonneg _) hgroup).1
  have hθpos : 0 < θ := mul_pos (mul_pos hlam hz) (Real.exp_pos _)
  have hrat' : (scales.ell:ℝ)/θ ≤ 1 := by
    convert hrat using 1 <;> dsimp only [θ,sourceFourierScale] <;> congr 1 <;> ring
  have hellθ : (scales.ell:ℝ) ≤ θ := (div_le_one hθpos).mp hrat'
  have hEscale : E+Real.log r ≤ lam*(scales.ell:ℝ)/10000 := by
    have hh := (div_le_iff₀ hlam).mp hE
    linarith only [hh]
  have hEθ : E ≤ θ/16 := by
    have hh := mul_le_mul_of_nonneg_right hlam₁ (Nat.cast_nonneg scales.ell : (0:ℝ) ≤ scales.ell)
    linarith only [hEscale,hellθ,hh,hL]
  have hθ128 : 128 ≤ θ := by
    have hh : (128:ℝ) ≤ Real.exp ((94/100:ℝ)*Real.log r) := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using h128
    exact hh.trans scales.fourier_lower
  have hell4 : 4 ≤ scales.ell := by
    have hb : (4:ℝ) ≤ Real.exp ((97/100:ℝ)*Real.log r) := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using h4
    have hh : (4:ℝ) ≤ (scales.ell:ℝ) := hb.trans scales.group_lower
    exact_mod_cast hh
  have hm := hmθ scales.m θ scales.packet_upper scales.fourier_lower
  have hdim := hdθ F z scales.ell d scales.F_ge_one scales.F_log_r hz scales.group_lower hd
  have hlogr := hlogθ (Real.log r) θ (by simpa only [pow_one] using hpoly) scales.fourier_lower
  have hellr : (scales.ell:ℝ) ≤ r := by linarith only [scales.group_upper,scales.r_pos]
  have hlog : Real.log (scales.ell:ℝ) ≤ θ/32 :=
    (Real.log_le_log (by exact_mod_cast scales.ell_pos) hellr).trans (by linarith only [hlogr])
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have hexpHalf : Real.exp (-C*F^2) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hCF,h2])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hlamSmall : lam ≤ 1/10 := by
    apply (div_le_iff₀ hF).mpr
    nlinarith only [hcsmall,scales.F_ge_one]
  have hθupper : θ ≤ (1/16:ℝ)*z := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hlamSmall hz.le) hexpHalf
      (Real.exp_pos _).le (show 0 ≤ (1/10:ℝ)*z by positivity)
    dsimp only [θ,sourceFourierScale]
    linarith only [hh,hz]
  have hhalf : (scales.ell:ℝ) ≤ 2*((scales.ell-scales.ell/2:ℕ):ℝ) := by
    exact_mod_cast (show scales.ell ≤ 2*(scales.ell-scales.ell/2) by omega)
  have hmix : Real.exp (E-(lam/4)*((scales.ell-scales.ell/2:ℕ):ℝ)) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left hhalf hlam.le
    have hlexp : E-(lam/4)*((scales.ell-scales.ell/2:ℕ):ℝ) ≤ -Real.log r := by
      have hp : 0 ≤ lam*(scales.ell:ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg _)
      nlinarith only [hEscale,hh,hp]
    calc
      _ ≤ Real.exp (-Real.log r) := Real.exp_le_exp.mpr hlexp
      _ = 1/r := by rw [Real.exp_neg,Real.exp_log scales.r_pos,one_div]
      _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hr2
  have hEnt := hentropy F (sourceDensity r z) z scales.ell scales.m s (A*(s+Real.log r)^2)
    scales.F_ge_one scales.F_log_r scales.density_pos (scales.density_upper.trans (by norm_num)) hz
    scales.density_order_lower (Nat.cast_nonneg _) scales.group_floor_upper (Nat.cast_nonneg _)
    scales.packet_upper hs₀ hs (mul_nonneg hA (sq_nonneg _)) (le_refl _)
  refine ⟨hEθ,hθ128,hell4,?_,?_,hlog,hθupper,hmix,?_⟩
  · linarith only [hm]
  · convert hdim using 1 <;> dsimp only [θ,sourceFourierScale] <;> ring
  · convert hEnt using 1 <;> simp only [Nat.cast_add,Nat.cast_one]
end BinaryAdjacencyRank
