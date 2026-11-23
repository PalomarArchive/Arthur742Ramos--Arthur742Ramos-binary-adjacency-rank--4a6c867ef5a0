module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public import BinaryAdjacencyRank.UniformTraceBudgets
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Polynomial bank counts and sublinear trace dimension leave an
absolute exponential physical atom bound after conditioning on a trace
cell. This uses the original physical multiplicity, including repeats. -/
theorem eventually_uniform_trace_cell_atom_budget (a₀ : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (X T P r : ℝ) (n : ℕ),
      Real.exp ((9/10:ℝ)*z) ≤ X → 0 < P → P ≤ z^a₀ →
      0 ≤ r → r ≤ z^2 → 0 ≤ T → X ≤ 4*P*(2:ℝ)^n*T →
      (n : ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log z) →
      2*r/T ≤ Real.exp (-(1/2:ℝ)*z) := by
  filter_upwards [eventually_uniform_power_comparison (9/10) 1 (1/10) (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (1/10) 1 (1/(10*((a₀:ℝ)+2))) (by norm_num) (by positivity),
    eventually_log_power_margin 1 (1/10) (by norm_num),
    eventually_ge_atTop (10*Real.log 8),eventually_gt_atTop (0:ℝ)]
    with z hnsmall hlogsmall hlogpower hz8 hz
  intro X T P r n hX hP hPup hr₀ hr hT hXT hn
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hTpos : 0 < T := by
    by_contra hh
    have hTzero : T=0 := le_antisymm (le_of_not_gt hh) hT
    rw [hTzero,mul_zero] at hXT
    exact (not_le_of_gt hXpos) hXT
  have hn' := hnsmall n z hn (by rw [one_mul,Real.exp_log hz])
  have hlog' := hlogsmall (Real.log z) z (by simpa only [pow_one] using hlogpower)
    (by rw [one_mul,Real.exp_log hz])
  have hlogcost : ((a₀:ℝ)+2)*Real.log z ≤ z/10 := by
    have hh := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (a₀:ℝ)+2 by positivity)
    convert hh using 1 <;> field_simp <;> ring
  have h8 : Real.log 8 ≤ z/10 := by linarith only [hz8]
  have hPn : 8*P*r*(2:ℝ)^n ≤ Real.exp ((4/10:ℝ)*z) := by
    have hmul := mul_le_mul hPup hr hr₀ (by positivity : 0 ≤ z^a₀)
    have hmul' := mul_le_mul hmul (two_pow_le_exp_nat n) (by positivity : 0 ≤ (2:ℝ)^n)
      (by positivity : 0 ≤ z^a₀*z^2)
    calc
      _ ≤ 8*(z^a₀*z^2*Real.exp (n:ℝ)) := by nlinarith only [hmul']
      _ = Real.exp (Real.log 8+((a₀:ℝ)+2)*Real.log z+(n:ℝ)) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8)]
        rw [add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log hz]
        rw [show (2:ℝ)*Real.log z = (2:ℕ)*Real.log z by norm_num,Real.exp_nat_mul,Real.exp_log hz]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [h8,hlogcost,hn'])
  have hquot : 2*r/T ≤ 8*P*r*(2:ℝ)^n/X := by
    apply (div_le_div_iff₀ hTpos hXpos).mpr
    have hh := mul_le_mul_of_nonneg_left hXT (show 0 ≤ 2*r by positivity)
    nlinarith only [hh]
  apply hquot.trans
  calc
    _ ≤ Real.exp ((4/10:ℝ)*z)/Real.exp ((9/10:ℝ)*z) :=
      div_le_div₀ (by positivity) hPn (Real.exp_pos _) hX
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

/-- The actual uniform law of any trace cell obeys the absolute atom
bound supplied by the source physical mass/multiplicity budget. -/
theorem physical_trace_cell_atom_bound {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [DecidableEq E]
    (X T : Finset Ω) (hTX : T ⊆ X) (f : Ω → E) (r : ℕ) (z : ℝ)
    (hcount : ∀ e, (X.filter (fun x => f x=e)).card ≤ 2*r)
    (hbudget : 2*(r:ℝ)/(T.card:ℝ) ≤ Real.exp (-(1/2:ℝ)*z)) (e : E) :
    (∑ x : Ω, if f x=e then (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤
      Real.exp (-(1/2:ℝ)*z) := by
  have hh := uniform_bank_atom_bound X T hTX f (2*r) hcount e
  exact hh.trans (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hbudget)
end BinaryAdjacencyRank
