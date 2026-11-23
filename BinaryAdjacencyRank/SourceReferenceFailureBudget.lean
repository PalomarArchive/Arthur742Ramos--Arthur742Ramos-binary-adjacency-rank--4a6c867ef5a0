module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public import BinaryAdjacencyRank.ReplacementErrorBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Any positive power lower scale makes its exponential error smaller
than every prescribed inverse power, uniformly in all later scale choices. -/
theorem eventually_source_exponential_error_bound (p c B : ℝ)
    (hp : 0 < p) (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ r : ℝ in atTop, ∀ x : ℝ,
      Real.exp (p*Real.log r) ≤ x → Real.exp (-c*x) ≤ Real.exp (-B*Real.log r) := by
  filter_upwards [eventually_log_power_margin 1 (p/2) (by positivity),
    eventually_uniform_power_comparison (p/2) p (c/B) (by linarith only [hp]) (by positivity)]
    with r hpoly hcomp
  intro x hx
  have hh := hcomp (Real.log r) x (by simpa only [pow_one] using hpoly) hx
  have hmul := mul_le_mul_of_nonneg_left hh hB.le
  have hid : B*((c/B)*x) = c*x := by field_simp
  rw [hid] at hmul
  exact Real.exp_le_exp.mpr (by linarith only [hmul])

/-- The actual terminal discard and simultaneous packet failure, a
polynomial number of reference degree tails, and the group variance error
have total probability below one quarter after one source threshold. -/
theorem eventually_source_reference_failure_budget :
    ∀ᶠ r : ℝ in atTop, ∀ g θ z : ℝ, 0 ≤ g → g ≤ r →
      Real.exp ((94/100:ℝ)*Real.log r) ≤ θ →
      Real.exp ((94/100:ℝ)*Real.log r) ≤ z →
      g*(2*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r))+Real.exp (-θ/32))+
        32*r^2*Real.exp (-10*Real.log r)+1/(2*Real.log r) < 1/4 := by
  filter_upwards [eventually_source_exponential_error_bound (94/100) (1/32) 10 (by norm_num) (by norm_num) (by norm_num),
    eventually_source_exponential_error_bound (94/100) (1/4) 10 (by norm_num) (by norm_num) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (128:ℝ)),eventually_gt_atTop (0:ℝ)]
    with r hθerr hzerr hL hr
  intro g θ z hg hgr hθ hz
  have h₁ : Real.exp (-θ/32) ≤ Real.exp (-10*Real.log r) := by
    convert hθerr θ hθ using 1 <;> congr 1 <;> ring
  have h₂ : Real.exp (-z/4) ≤ Real.exp (-10*Real.log r) := by
    convert hzerr z hz using 1 <;> congr 1 <;> ring
  have hgroup : g*(2*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r))+Real.exp (-θ/32)) ≤
      7*r*Real.exp (-10*Real.log r) := by
    have hh := mul_le_mul_of_nonneg_left (show 2*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r))+
      Real.exp (-θ/32) ≤ 7*Real.exp (-10*Real.log r) by linarith only [h₁,h₂]) hg
    have hh' := mul_le_mul_of_nonneg_right hgr (show 0 ≤ 7*Real.exp (-10*Real.log r) by positivity)
    nlinarith only [hh,hh']
  have he₁ : r*Real.exp (-10*Real.log r) = Real.exp (-9*Real.log r) := by
    calc
      _ = Real.exp (Real.log r)*Real.exp (-10*Real.log r) :=
        congrArg (fun t => t*Real.exp (-10*Real.log r)) (Real.exp_log hr).symm
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he₂ : r^2*Real.exp (-10*Real.log r) = Real.exp (-8*Real.log r) := by
    calc
      _ = Real.exp (Real.log r)^2*Real.exp (-10*Real.log r) :=
        congrArg (fun t => t^2*Real.exp (-10*Real.log r)) (Real.exp_log hr).symm
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; norm_num; ring
  have ha₁ := scalar_exponential_decay_absorption 112 9 0 (Real.log r) (by linarith only [hL])
  have ha₂ := scalar_exponential_decay_absorption 512 8 0 (Real.log r) (by linarith only [hL])
  simp only [neg_zero,zero_mul,Real.exp_zero] at ha₁ ha₂
  have hgroup' : g*(2*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r))+Real.exp (-θ/32)) ≤ 1/16 := by
    have hh : 7*r*Real.exp (-10*Real.log r) = 7*Real.exp (-9*Real.log r) := by rw [mul_assoc,he₁]
    rw [hh] at hgroup
    linarith only [hgroup,ha₁]
  have hdeg : 32*r^2*Real.exp (-10*Real.log r) ≤ 1/16 := by
    rw [mul_assoc,he₂]
    linarith only [ha₂]
  have htail : 1/(2*Real.log r) ≤ 1/256 := by
    apply (div_le_iff₀ (by linarith only [hL] : 0 < 2*Real.log r)).mpr
    linarith only [hL]
  linarith only [hgroup',hdeg,htail]
end BinaryAdjacencyRank
