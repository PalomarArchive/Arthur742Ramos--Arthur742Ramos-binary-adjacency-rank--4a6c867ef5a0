module
public import BinaryAdjacencyRank.SourceScales
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- One source constant choice and scalar threshold construct every
rounded scale used by the canonical reserve and reference arguments. -/
theorem exists_uniform_source_scales (c₀ C τ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC : 16 ≤ C) (hτ : 0 < τ) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 ∧
      ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ z → 1 ≤ F →
        F^3 ≤ c^3*Real.log z → r ≤ Real.exp ((1+b/F)*Real.log z) → z ≤ 2*r →
        Nonempty (SourceScales r z F c₀ C b τ) := by
  obtain ⟨b,c,hb,hbsmall,hbτ,hc,hcsmall,hcτ,hcub,hchoice⟩ :=
    exists_uniform_source_parameter_choice c₀ C τ 2 hc₀ hc₀small hC hτ (by norm_num)
  refine ⟨b,c,hb,hbsmall,hbτ,hc,hcsmall,hcτ,hcub,?_⟩
  filter_upwards [hchoice,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (4:ℝ)] with r hchoice hL hr
  intro z F hz hF hcut hrank hzupper
  let a := sourceDensity r z
  let ell := ⌊sourceGroupExpression r z F C⌋₊
  let g := ⌊2*r/(ell:ℝ)⌋₊
  obtain ⟨m,hell,hg,hm,heven,hround,helllo,hellup,hhlo,hhup,hgup,hmlo,hmup,htup,hMup,
    hcube,halower,har,hzup,hzpower,hθpower,hMixpower,hquad⟩ := hchoice z F hz hF hcut hrank hzupper
  have hrpos : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have ha : 0 < a := lt_of_lt_of_le (by positivity : 0 < (1/10:ℝ)*Real.exp (-(b/F)*Real.log r)) halower
  have hlog := (contradiction_log_scale_bounds r z F b 2 hr₁ hz hF hb.le (by norm_num) hrank hzupper).1
  have hbF : b ≤ F := (by linarith only [hbsmall] : b ≤ 1).trans hF
  have hzstrong' := contradiction_order_lower_scale r z F b hr₁ hz hF hb.le hbF hlog
  have hbdiv : b/F ≤ b := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hF)).mpr
    nlinarith only [hb,hF]
  have hzstrong : Real.exp ((1-b)*Real.log r) ≤ z := by
    apply (Real.exp_le_exp.mpr ?_).trans hzstrong'
    have hh := mul_le_mul_of_nonneg_right hbdiv hL₀
    nlinarith only [hh]
  have hFz : F^3 ≤ Real.log z := by
    have hh := mul_le_mul_of_nonneg_right (show c^3 ≤ 1 by linarith only [hcub]) (Real.log_nonneg hz)
    exact hcut.trans (by simpa only [one_mul] using hh)
  have hfloorUpper : (ell:ℝ) ≤ sourceGroupExpression r z F C := Nat.floor_le (by
    dsimp only [sourceGroupExpression]
    positivity)
  have hfloorLower : sourceGroupExpression r z F C/2 ≤ (ell:ℝ) := by
    have hlt := Nat.lt_floor_add_one (sourceGroupExpression r z F C)
    have hone : (1:ℝ) ≤ ell := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hell)
    change sourceGroupExpression r z F C < (ell:ℝ)+1 at hlt
    linarith only [hlt,hone]
  have hpower (p : ℝ) (hp : p ≤ 1) : Real.exp (p*Real.log r) ≤ r := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp hL₀)
    simpa only [one_mul,Real.exp_log hrpos] using hh
  have htr : ((g*m:ℕ):ℝ) ≤ r := htup.trans (hpower (55/100) (by norm_num))
  have hfull : ((g*ell+g*m:ℕ):ℝ) ≤ 3*r := by
    rw [Nat.cast_add]
    linarith only [hhup,htr]
  have hteven : Even (g*m) := by
    obtain ⟨k,hk⟩ := heven
    refine ⟨g*k,?_⟩
    rw [hk]
    ring
  have hmle : m ≤ g*m := Nat.le_mul_of_pos_left m hg
  norm_num only [show (10:ℝ)*2=20 by norm_num] at hzup
  exact ⟨{
    ell := ell
    g := g
    m := m
    ell_literal := rfl
    g_literal := rfl
    ell_pos := hell
    g_pos := hg
    m_pos := hm
    m_even := heven
    t_even := hteven
    m_round := hround
    m_le_t := hmle
    r_pos := hrpos
    log_r_ge_one := hL
    z_ge_one := hz
    F_ge_one := hF
    F_log_r := hcube
    F_log_z := hFz
    density_pos := ha
    density_upper := min_le_right _ _
    density_lower := halower
    density_order_lower := har
    density_order_upper := hzup
    group_floor_lower := hfloorLower
    group_floor_upper := hfloorUpper
    group_lower := helllo
    group_upper := hellup
    ordinary_large := hhlo
    ordinary_upper := hhup
    groups_upper := hgup
    groups_le_r := hgup.trans (hpower (4/100) (by norm_num))
    packet_lower := hmlo
    packet_upper := hmup
    controller_upper := htup
    correction_upper := hMup
    full_main_upper := hfull
    z_lower := hzstrong
    z_lower_power := hzpower
    z_upper := hzupper
    fourier_lower := hθpower
    mixing_lower := hMixpower
    quadratic_budget := hquad }⟩
end BinaryAdjacencyRank
