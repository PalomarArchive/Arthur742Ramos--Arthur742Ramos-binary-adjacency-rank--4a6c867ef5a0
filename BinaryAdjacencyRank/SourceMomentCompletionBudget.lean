module
public import BinaryAdjacencyRank.UniformSourceHalfMixing
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A small row-sum mixing length supplies any prescribed polynomial
completion error from the full moment-and-gap bound. -/
theorem source_moment_completion_exponent (E g q lam ell B L : ℝ)
    (hlam : 0 ≤ lam) (hell : 0 ≤ ell) (hq : ell/2 ≤ q) (hg : lam/2 ≤ g)
    (hbudget : E+B*L ≤ lam*ell/8) :
    Real.exp (E-g*q) ≤ Real.exp (-B*L) := by
  have hq₀ : 0 ≤ q := by linarith only [hell,hq]
  have h₁ := mul_le_mul_of_nonneg_right hg hq₀
  have h₂ := mul_le_mul_of_nonneg_left hq hlam
  have h₃ := mul_nonneg hlam hell
  apply Real.exp_le_exp.mpr
  nlinarith only [h₁,h₂,h₃,hbudget]

/-- The source half-group length covers the literal twice-dyadic
moment exponent below sqrt(r), uniformly for every permissible dyadic k. -/
theorem eventually_source_dyadic_moment_block_length :
    ∀ᶠ r : ℝ in atTop, ∀ ell k : ℕ,
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      (2:ℝ)^(2*k) ≤ r → 2*(2^k) ≤ ell/2 := by
  filter_upwards [eventually_source_half_group_lengths,
    eventually_constant_power_margin 2 (1/2) (96/100) (by norm_num),
    eventually_gt_atTop (0:ℝ)] with r hhalf h2 hr
  intro ell k hell hk
  have hblock := (hhalf ell hell).2.1
  have hpow : (2:ℝ)^k ≤ Real.sqrt r := by
    apply Real.le_sqrt_of_sq_le
    convert hk using 1 <;> rw [← pow_mul] <;> congr 1 <;> omega
  have hsqrt : Real.sqrt r = Real.exp ((1/2 : ℝ)*Real.log r) := by
    rw [show (1/2 : ℝ)*Real.log r = Real.log r/2 by ring,Real.exp_half,Real.exp_log hr]
  have hh : 2*((2:ℝ)^k) ≤ (ell/2 : ℕ) := by
    calc
      _ ≤ 2*Real.sqrt r := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ Real.exp ((96/100 : ℝ)*Real.log r) := by rwa [hsqrt]
      _ ≤ _ := hblock
  exact_mod_cast hh
end BinaryAdjacencyRank
