module
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Uniform power margins may be used for arbitrary quantities chosen
later, including integer role counts and the varying spectrum threshold. -/
theorem eventually_uniform_power_comparison (p q ε : ℝ) (hpq : p < q) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ x y : ℝ,
      x ≤ Real.exp (p*Real.log r) → Real.exp (q*Real.log r) ≤ y → x ≤ ε*y := by
  filter_upwards [eventually_constant_power_margin (1/ε) p q hpq] with r hr
  intro x y hx hy
  have hh := mul_le_mul_of_nonneg_left (hr.trans hy) hε.le
  have he : ε*((1/ε)*Real.exp (p*Real.log r)) = Real.exp (p*Real.log r) := by field_simp
  rw [he] at hh
  exact hx.trans hh

/-- The polynomial role estimates imply all smallness comparisons
which do not depend on the exact group/entropy or dyadic ratios. -/
theorem eventually_source_polynomial_smallness (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ n m ell θ v : ℝ,
      n ≤ Real.exp ((85/100 : ℝ)*Real.log r) →
      m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      Real.exp ((94/100 : ℝ)*Real.log r) ≤ θ →
      v ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      n ≤ ε*θ ∧ m ≤ ε*ell ∧ m ≤ ε*θ ∧ v ≤ ε*ell ∧
        Real.sqrt r ≤ ε*ell ∧ Real.log r ≤ ε*θ := by
  filter_upwards [eventually_uniform_power_comparison (85/100) (94/100) ε (by norm_num) hε,
    eventually_uniform_power_comparison (51/100) (97/100) ε (by norm_num) hε,
    eventually_uniform_power_comparison (51/100) (94/100) ε (by norm_num) hε,
    eventually_uniform_power_comparison (86/100) (97/100) ε (by norm_num) hε,
    eventually_uniform_power_comparison (1/2) (97/100) ε (by norm_num) hε,
    eventually_uniform_power_comparison (1/100) (94/100) ε (by norm_num) hε,
    eventually_log_power_margin 1 (1/100) (by norm_num),eventually_gt_atTop (0:ℝ)]
    with r hn hmell hmθ hv hroot hlog hpoly hr
  intro n m ell θ v hnb hmb hell hθ hvb
  have hsqrt : Real.sqrt r = Real.exp ((1/2 : ℝ)*Real.log r) := by
    rw [show (1/2 : ℝ)*Real.log r = Real.log r/2 by ring,Real.exp_half,Real.exp_log hr]
  exact ⟨hn n θ hnb hθ,hmell m ell hmb hell,hmθ m θ hmb hθ,hv v ell hvb hell,
    hroot _ ell (le_of_eq hsqrt) hell,hlog _ θ (by simpa only [pow_one] using hpoly) hθ⟩
end BinaryAdjacencyRank
