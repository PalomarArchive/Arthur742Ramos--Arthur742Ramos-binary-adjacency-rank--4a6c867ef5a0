module
public import BinaryAdjacencyRank.UniformContradictionScales
public import BinaryAdjacencyRank.SourceRoleRounding
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The literal rounded source group size has a uniform polynomial
lower bound and is at most one hundredth of regular order. -/
theorem eventually_uniform_source_groups (C b : ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a → a ≤ 1/10 →
      let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
      0 < ell ∧ Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧
        (ell : ℝ) ≤ r/100 := by
  have hlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (100*Real.log 2)))
  filter_upwards [eventually_source_group_scale_lower C (1/100) b hC (by norm_num),hlog,eventually_ge_atTop (2 : ℝ)]
    with r hgroup hlog hr
  intro F a hF hcubic ha ha₁
  dsimp only
  have hL : 1 ≤ Real.log r := (le_max_left _ _).trans hlog
  have hrpos : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := (Real.log_nonneg_iff hrpos).mp (by linarith only [hL])
  have ha₀ : 0 < a := (mul_pos (by norm_num : (0:ℝ) < 1/10) (Real.exp_pos _)).trans_le ha
  let X := a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8
  have hX : Real.exp ((98/100 : ℝ)*Real.log r) ≤ X := by
    apply le_trans (Real.exp_le_exp.mpr ?_) (hgroup F a hF hcubic ha)
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ Real.log r by linarith only [hL])
    nlinarith only [hh,hL]
  have htwo : (2 : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by
    have hh := (le_max_right _ _).trans hlog
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    linarith only [hh]
  have hX₂ : 2 ≤ X := by
    apply htwo.trans (le_trans (Real.exp_le_exp.mpr ?_) hX)
    nlinarith only [hL]
  obtain ⟨hell,hlo,hup⟩ := source_group_floor_bounds X hX₂
  have hsmall : X ≤ r/100 := by
    have ha₄ : a^4 ≤ (1/100 : ℝ) := by
      have hh := pow_le_pow_left₀ ha₀.le ha₁ 4
      norm_num at hh
      linarith only [hh]
    have he : Real.exp (-2*C*F^2) ≤ 1 := Real.exp_le_one_iff.mpr (by have hh := mul_nonneg hC (sq_nonneg F); nlinarith only [hh])
    have hL₈ : 1 ≤ (Real.log r)^8 := one_le_pow₀ hL
    have hn : a^4*r*Real.exp (-2*C*F^2) ≤ r/100 := by
      calc
        _ ≤ a^4*r*1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ (1/100 : ℝ)*r := by nlinarith only [mul_le_mul_of_nonneg_right ha₄ hrpos.le]
        _ = _ := by ring
    dsimp [X]
    apply (div_le_iff₀ (pow_pos (by linarith only [hL] : 0 < Real.log r) 8)).mpr
    exact hn.trans (by nlinarith only [mul_le_mul_of_nonneg_left hL₈ (show 0 ≤ r/100 by positivity)])
  refine ⟨hell,?_,hup.trans hsmall⟩
  have hh : 2*Real.exp ((97/100 : ℝ)*Real.log r) ≤ X := by
    calc
      _ ≤ Real.exp ((1/100 : ℝ)*Real.log r)*Real.exp ((97/100 : ℝ)*Real.log r) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp ((98/100 : ℝ)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ X := hX
  linarith only [hh,hlo]

/-- Rounding sqrt(r)(log r)^6 to an even packet size costs only an
arbitrarily small power of regular order. -/
theorem eventually_uniform_source_packet_bounds :
    ∀ᶠ r : ℝ in atTop, ∃ m : ℕ, 0 < m ∧ Even m ∧
      |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) := by
  have hpoly := Real.tendsto_log_atTop.eventually
    (eventually_power_le_exp 6 (1/200) (by norm_num))
  have hlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 4 (200*Real.log 2)))
  filter_upwards [hpoly,hlog,eventually_ge_atTop (2 : ℝ)] with r hpoly hlog hr
  have hL : 4 ≤ Real.log r := (le_max_left _ _).trans hlog
  have hrpos : 0 < r := by linarith only [hr]
  have hsqrt : Real.sqrt r = Real.exp ((1/2 : ℝ)*Real.log r) := by
    rw [show (1/2 : ℝ)*Real.log r = Real.log r/2 by ring,Real.exp_half,Real.exp_log hrpos]
  have hL₆ : 1 ≤ (Real.log r)^6 := one_le_pow₀ (show 1 ≤ Real.log r by linarith only [hL])
  have hroot₂ : 2 ≤ Real.sqrt r := by
    rw [hsqrt]
    have hh := Real.add_one_le_exp ((1/2 : ℝ)*Real.log r)
    linarith only [hh,hL]
  have hx : 2 ≤ Real.sqrt r*(Real.log r)^6 := by
    nlinarith only [mul_le_mul_of_nonneg_left hL₆ (Real.sqrt_nonneg r),hroot₂]
  obtain ⟨m,hm,heven,herr,hlo,hup⟩ := exists_source_even_rounding _ hx
  have htwo : (2 : ℝ) ≤ Real.exp ((1/200 : ℝ)*Real.log r) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hh := (le_max_right _ _).trans hlog
    linarith only [hh]
  refine ⟨m,hm,heven,herr,?_,?_⟩
  · have hh : 2*Real.exp ((49/100 : ℝ)*Real.log r) ≤ Real.sqrt r*(Real.log r)^6 := by
      calc
        _ ≤ Real.exp ((1/200 : ℝ)*Real.log r)*Real.exp ((49/100 : ℝ)*Real.log r) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ = Real.exp ((99/200 : ℝ)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((1/2 : ℝ)*Real.log r) := Real.exp_le_exp.mpr (by nlinarith only [hL])
        _ ≤ Real.sqrt r*(Real.log r)^6 := by rw [← hsqrt]; nlinarith only [mul_le_mul_of_nonneg_left hL₆ (Real.sqrt_nonneg r)]
    linarith only [hh,hlo]
  · calc
      _ ≤ 2*(Real.sqrt r*(Real.log r)^6) := hup
      _ ≤ Real.exp ((1/200 : ℝ)*Real.log r)*(Real.exp ((1/2 : ℝ)*Real.log r)*Real.exp ((1/200 : ℝ)*Real.log r)) :=
        mul_le_mul htwo (by rw [hsqrt]; exact mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
end BinaryAdjacencyRank
