module
public import BinaryAdjacencyRank.SourceScaledRecordBudget
public import BinaryAdjacencyRank.SourceScales
public import BinaryAdjacencyRank.SourceExceptionalCutoff
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The source graph scales discharge the actual terminal genericity,
exceptional cutoff and row-character cost inequalities simultaneously. -/
theorem eventually_source_terminal_deletion_budgets (c C b κ τ : ℝ)
    (hC : 0 ≤ C) (hb : b ≤ 1/10000) (hκ : κ ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ (z F : ℝ)
      (scales : SourceScales r z F c C b τ) (q s : ℝ),
      0 ≤ q → q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      0 ≤ s → s ≤ 136*(r*Real.log r/z) →
    let B := (q+s)*Real.log 2+2*κ*z
    let H := 102*r*Real.log r
    let t := ((scales.ell-1:ℕ):ℝ)*Real.log 2
    let q₀ := ⌈4*H/((1/4:ℝ)*z)⌉₊+1
    s ≤ Real.exp ((1/100:ℝ)*Real.log r) ∧
      ((scales.m+scales.m:ℕ):ℝ)*Real.log 2+B+Real.log 2 ≤ ((1/16:ℝ)-1/64)*z ∧
      ((scales.m+scales.m:ℕ):ℝ)*Real.log 2+B ≤ ((1/2:ℝ)-1/4)*z ∧
      0 ≤ t ∧ 1 ≤ (1/4:ℝ)*z-t ∧ 8 ≤ (1/64:ℝ)*z ∧
      t*(q₀:ℝ) ≤ (1/64:ℝ)*z/4 ∧
      2*H-((1/4:ℝ)*z-t)*((q₀+1:ℕ):ℝ) ≤ -(1/64:ℝ)*z := by
  filter_upwards [eventually_source_scaled_record_budget 136 b (by norm_num) hb,
    eventually_constant_power_margin 2 (85/100) (86/100) (by norm_num),
    eventually_uniform_power_comparison (51/100) (99/100) (1/1000) (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (86/100) (99/100) (1/1000) (by norm_num) (by norm_num),
    eventually_constant_power_margin 1000 0 (99/100) (by norm_num),
    eventually_uniform_source_logarithmic_budgets 1 (1/1000000) (by norm_num) (by norm_num)]
    with r hsbound hn hmbound hnbound hz1000 hratios
  intro z F scales q s hq₀ hq hs₀ hs
  dsimp only
  let L := Real.log r
  let star := r*L/z
  let H := 102*r*L
  let t := ((scales.ell-1:ℕ):ℝ)*Real.log 2
  have hz : 0 < z := zero_lt_one.trans_le scales.z_ge_one
  have hL : 0 < L := zero_lt_one.trans_le scales.log_r_ge_one
  have h2₀ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have hsbound' : s ≤ Real.exp ((1/100:ℝ)*L) := hs.trans (hsbound z scales.z_lower)
  have hsup : s ≤ Real.exp ((85/100:ℝ)*L) := hsbound'.trans
    (Real.exp_le_exp.mpr (by dsimp only [L]; nlinarith only [scales.log_r_ge_one]))
  have hns : q+s ≤ Real.exp ((86/100:ℝ)*L) :=
    (show q+s ≤ 2*Real.exp ((85/100:ℝ)*L) by linarith only [hq,hsup]).trans hn
  have hmz : (scales.m:ℝ) ≤ z/1000 := by
    have hh := hmbound scales.m z scales.packet_upper scales.z_lower_power
    linarith only [hh]
  have hnz : q+s ≤ z/1000 := by
    have hh := hnbound (q+s) z hns scales.z_lower_power
    linarith only [hh]
  have hzlarge : 1000 ≤ z := by
    have hh : (1000:ℝ) ≤ Real.exp ((99/100:ℝ)*L) := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using hz1000
    exact hh.trans scales.z_lower_power
  have h2z : Real.log (2:ℝ) ≤ z/1000 := by linarith only [h2,hzlarge]
  have hκz := mul_le_mul_of_nonneg_right hκ hz.le
  have hm2 := mul_le_mul_of_nonneg_right hmz h2₀
  have hn2 := mul_le_mul_of_nonneg_right hnz h2₀
  have hz2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ z/1000 by positivity)
  have hFlog : F ≤ L := (le_self_pow₀ scales.F_ge_one (by decide : (3:ℕ)≠0)).trans scales.F_log_r
  have hE : Real.exp (-C*F^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hC,sq_nonneg F])
  have hell : (scales.ell:ℝ) ≤ (sourceDensity r z)^4*r*Real.exp (-C*F^2)^2/L^8 := by
    have he : Real.exp (-C*F^2)^2=Real.exp (-2*C*F^2) := by
      rw [pow_two,← Real.exp_add]; congr 1; ring
    rw [he]
    exact scales.group_floor_upper
  have hrat := hratios (sourceDensity r z) z F (Real.exp (-C*F^2)) scales.ell
    scales.density_pos (scales.density_upper.trans (by norm_num)) hz
    (zero_lt_one.trans_le scales.F_ge_one) hFlog (Real.exp_pos _) hE scales.density_order_lower
    (Nat.cast_nonneg _) hell
  have hden : 0 < 1*z*Real.exp (-C*F^2)/F :=
    div_pos (mul_pos (mul_pos (by norm_num) hz) (Real.exp_pos _)) (zero_lt_one.trans_le scales.F_ge_one)
  have hdenle : 1*z*Real.exp (-C*F^2)/F ≤ z := by
    apply (div_le_iff₀ (zero_lt_one.trans_le scales.F_ge_one)).mpr
    have hmul := mul_le_mul_of_nonneg_left hE hz.le
    have hFmul := mul_le_mul_of_nonneg_left scales.F_ge_one hz.le
    nlinarith only [hmul,hFmul]
  have helz : (scales.ell:ℝ)/z ≤ (1/1000000:ℝ) := by
    have hh := (div_le_iff₀ hden).mp hrat.1
    apply (div_le_iff₀ hz).mpr
    exact hh.trans (mul_le_mul_of_nonneg_left hdenle (by norm_num : (0:ℝ) ≤ 1/1000000))
  have ht₀ : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) h2₀
  have htel : t ≤ (scales.ell:ℝ) := by
    have hh : ((scales.ell-1:ℕ):ℝ) ≤ (scales.ell:ℝ) := by exact_mod_cast Nat.sub_le scales.ell 1
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (by simpa only [mul_one] using hh)
  have htSmall : t/z ≤ (1/1000000:ℝ) := (div_le_div_of_nonneg_right htel hz.le).trans helz
  have hstar₀ : 0 ≤ star := div_nonneg (mul_nonneg scales.r_pos.le hL.le) hz.le
  have htCost : t*star/z ≤ (1/1000000:ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htel hstar₀) hz.le).trans hrat.2.1
  have htz : t ≤ (1/4:ℝ)*z/2 := by
    have hh := (div_le_iff₀ hz).mp htSmall
    linarith only [hh,hzlarge]
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num) scales.r_pos.le) hL.le
  have hHs : H ≤ 102*star*z := by
    have he : 102*star*z=H := by
      dsimp only [H,star]
      field_simp
      <;> ring
    exact he.ge
  have hcost := source_exceptional_cutoff_cost H (1/4) (1/64) z star t 102 (1/1000000)
    hH (by norm_num) hz hstar₀ ht₀ (by norm_num) hHs htCost htSmall (by norm_num)
  have hcut := source_exceptional_cutoff_decay H (1/4) (1/64) z t hH (by norm_num) hz (by norm_num) htz
  refine ⟨hsbound',?_,?_,ht₀,?_,?_,?_,?_⟩
  · push_cast
    nlinarith only [hm2,hn2,hz2,hκz,h2z,hzlarge]
  · push_cast
    nlinarith only [hm2,hn2,hz2,hκz,hzlarge]
  · linarith only [htz,hzlarge]
  · linarith only [hzlarge]
  · exact hcost
  · exact hcut
end BinaryAdjacencyRank
