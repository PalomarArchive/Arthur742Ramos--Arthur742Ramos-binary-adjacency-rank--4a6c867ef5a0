module
public import BinaryAdjacencyRank.UniformCubicSquare
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A cubic rank restriction turns exponential decay in L/F into
uniform decay against every fixed polynomial in the logarithmic scale L. -/
theorem eventually_uniform_rank_factor_decay (k : ℕ) (τ ε : ℝ)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F^3 ≤ L →
      L^k*Real.exp (-τ*L/F) ≤ ε := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*k : ℕ) : ℝ) τ hτ
  have he : ∀ᶠ x : ℝ in atTop, x^(2*k)*Real.exp (-τ*x) < ε := by
    simpa only [Real.rpow_natCast] using ht.eventually_lt_const hε
  filter_upwards [Real.tendsto_sqrt_atTop.eventually he,eventually_ge_atTop (1 : ℝ)] with L hsmall hL
  intro F hF hcubic
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hF₂ : F^2 ≤ L := by
    have hh := mul_le_mul_of_nonneg_right hF (sq_nonneg F)
    nlinarith only [hh,hcubic]
  have hroot := Real.sqrt_nonneg L
  have hroot₂ := Real.sq_sqrt hL₀
  have hFroot : F ≤ Real.sqrt L := by nlinarith only [hF₂,hroot₂,hroot,hFpos]
  have hratio : Real.sqrt L ≤ L/F := by
    apply (le_div_iff₀ hFpos).mpr
    have hh := mul_le_mul_of_nonneg_left hFroot hroot
    nlinarith only [hh,hroot₂]
  have hdecay : Real.exp (-τ*L/F) ≤ Real.exp (-τ*Real.sqrt L) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hratio hτ.le
    convert neg_le_neg hh using 1 <;> ring
  have hp : L^k = (Real.sqrt L)^(2*k) := by
    rw [pow_mul,hroot₂]
  calc
    _ ≤ L^k*Real.exp (-τ*Real.sqrt L) := mul_le_mul_of_nonneg_left hdecay (pow_nonneg hL₀ _)
    _ = (Real.sqrt L)^(2*k)*Real.exp (-τ*Real.sqrt L) := by rw [hp]
    _ ≤ ε := hsmall.le

/-- The decay estimate has one regular-order threshold before the
rank factor, and includes any fixed polynomial cost in F. -/
theorem eventually_uniform_log_rank_factor_decay (k q : ℕ) (τ ε : ℝ)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      F^q*(Real.log r)^k*Real.exp (-τ*Real.log r/F) ≤ ε := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_uniform_rank_factor_decay (q+k) τ ε hτ hε)] with r hr
  intro F hF hcubic
  have hFlog : F ≤ Real.log r := by
    have hh : F ≤ F^3 := by simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
    exact hh.trans hcubic
  have hlog : 0 ≤ Real.log r := (zero_lt_one.trans_le hF).le.trans hFlog
  have hp := pow_le_pow_left₀ (zero_lt_one.trans_le hF).le hFlog q
  have hm := mul_le_mul_of_nonneg_right hp (pow_nonneg hlog k)
  have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-τ*Real.log r/F)).le
  rw [← pow_add] at hm'
  exact hm'.trans (hr F hF hcubic)
end BinaryAdjacencyRank
