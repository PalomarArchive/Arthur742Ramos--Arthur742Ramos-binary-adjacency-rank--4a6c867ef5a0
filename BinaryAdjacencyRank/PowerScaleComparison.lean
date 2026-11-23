module
public import BinaryAdjacencyRank.UniformReserveBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Every strict power margin absorbs a fixed multiplicative constant,
with an explicit threshold independent of later construction parameters. -/
theorem eventually_constant_power_margin (C p q : ℝ) (hpq : p < q) :
    ∀ᶠ r : ℝ in atTop, C*Real.exp (p*Real.log r) ≤ Real.exp (q*Real.log r) := by
  let A := max 1 C
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hCA : C ≤ A := le_max_right _ _
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log A/(q-p)))] with r hr
  have hh := (div_le_iff₀ (sub_pos.mpr hpq)).mp hr
  have hbound : A ≤ Real.exp ((q-p)*Real.log r) :=
    (Real.exp_log hA).symm.trans_le (Real.exp_le_exp.mpr (by simpa only [mul_comm] using hh))
  calc
    _ ≤ Real.exp ((q-p)*Real.log r)*Real.exp (p*Real.log r) :=
      mul_le_mul_of_nonneg_right (hCA.trans hbound) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Any fixed power of log r is dominated by every positive power of r. -/
theorem eventually_log_power_margin (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (Real.log r)^k ≤ Real.exp (ε*Real.log r) :=
  Real.tendsto_log_atTop.eventually (eventually_power_le_exp k ε hε)

/-- A quotient of two positive power scales keeps the difference of
exponents; this form matches the source's integer group-count estimate. -/
theorem power_scale_quotient_bound (r x y p q : ℝ) (hx : x ≤ Real.exp (p*Real.log r))
    (hy : Real.exp (q*Real.log r) ≤ y) (hx₀ : 0 ≤ x) :
    x/y ≤ Real.exp ((p-q)*Real.log r) := by
  have hypos : 0 < y := (Real.exp_pos _).trans_le hy
  calc
    _ ≤ Real.exp (p*Real.log r)/Real.exp (q*Real.log r) :=
      div_le_div₀ (Real.exp_pos _).le hx (Real.exp_pos _) hy
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

/-- Multiplying finite power bounds adds exponents exactly. -/
theorem power_scale_product_bound (r x y p q : ℝ) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ Real.exp (p*Real.log r)) (hy : y ≤ Real.exp (q*Real.log r)) :
    x*y ≤ Real.exp ((p+q)*Real.log r) := by
  calc
    _ ≤ Real.exp (p*Real.log r)*Real.exp (q*Real.log r) :=
      mul_le_mul hx hy hy₀ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end BinaryAdjacencyRank
