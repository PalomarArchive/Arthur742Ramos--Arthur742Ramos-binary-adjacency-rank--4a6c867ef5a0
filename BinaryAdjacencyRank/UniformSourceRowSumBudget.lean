module
public import BinaryAdjacencyRank.UniformSourceMixingBudget
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The complete source row-sum mixing length is smaller than each
group, uniformly after the energy estimate and source constants are fixed. -/
theorem eventually_uniform_source_row_sum_budget (C τ b K A c ε : ℝ)
    (hτ : 0 < τ) (hK : 0 < K) (hA : 0 < A) (hε : 0 < ε) (hb : 3*b ≤ τ/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell n E : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ τ*Real.log r/(4*F) →
      (E+Real.log r)/(c/F) ≤
        A*(z*F^2*Real.exp (-τ*Real.log r/F)+(n+Real.log r+1)*F^2) →
      Real.sqrt r+(E+Real.log r)/(c/F) ≤ ε*ell := by
  let δ := ε/(8*A)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_uniform_source_mixing_budget C τ b K δ hτ hK hδ hb,
    eventually_uniform_power_comparison (86/100) (97/100) δ (by norm_num) hδ,
    eventually_uniform_power_comparison (1/100) (97/100) δ (by norm_num) hδ,
    eventually_uniform_power_comparison (1/2) (97/100) (ε/2) (by norm_num) (by positivity),
    eventually_log_power_margin 2 (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hmix hnsmall hlogsmall hsqrtsmall hpoly hL hr
  intro F a z ell n E hF hcube ha hz hell hn hgroup hzupper halower hquad henergy
  have hellpos : 0 < ell := (Real.exp_pos _).trans_le hell
  have hterm := hmix F a z ell hF hcube ha hz hellpos hgroup hzupper halower hquad
  have hterm' := (div_le_iff₀ hellpos).mp hterm
  have hn' := hnsmall (n*F^2) ell hn hell
  have hF₂ : F^2 ≤ Real.log r := by
    have hh := mul_le_mul_of_nonneg_right hF (sq_nonneg F)
    nlinarith only [hh,hcube]
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hLF : Real.log r*F^2 ≤ (Real.log r)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hF₂ hL₀]
  have hFLL : F^2 ≤ (Real.log r)^2 := by nlinarith only [hF₂,hL]
  have hlogbudget := hlogsmall ((Real.log r)^2) ell hpoly hell
  have hrem : (n+Real.log r+1)*F^2 ≤ 3*δ*ell := by
    linarith only [hn',hLF.trans hlogbudget,hFLL.trans hlogbudget]
  have hEbound : (E+Real.log r)/(c/F) ≤ (ε/2)*ell := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hterm' hrem) hA.le
    have he : A*(δ*ell+3*δ*ell) = (ε/2)*ell := by dsimp [δ]; field_simp; ring
    rw [he] at hh
    exact henergy.trans hh
  have hsqrt : Real.sqrt r ≤ (ε/2)*ell := by
    apply hsqrtsmall _ ell ?_ hell
    rw [show (1/2 : ℝ)*Real.log r = Real.log r/2 by ring,Real.exp_half,Real.exp_log hr]
  linarith only [hEbound,hsqrt]
end BinaryAdjacencyRank
