module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Fixed-gap row-sum mixing is smaller than any prescribed polynomial
error for the actual source packet and half-group power ranges. -/
theorem eventually_source_half_group_mixing (q B : ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hB : 0 < B) :
    ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((96/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      (2:ℝ)^m*q^ell ≤ Real.exp (-B*Real.log r) := by
  let γ := -Real.log q
  have hγ : 0 < γ := neg_pos.mpr (Real.log_neg hq hq₁)
  have hlog₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hε₁ : 0 < γ/(2*Real.log 2) := by positivity
  have hε₂ : 0 < γ/(2*B) := by positivity
  filter_upwards [eventually_uniform_power_comparison (51/100) (96/100) (γ/(2*Real.log 2)) (by norm_num) hε₁,
    eventually_uniform_power_comparison (1/100) (96/100) (γ/(2*B)) (by norm_num) hε₂,
    eventually_log_power_margin 1 (1/100) (by norm_num)] with r hmcomp hLcomp hpoly
  intro m ell hm hell
  have h₁ := hmcomp m ell hm hell
  have h₂ := hLcomp (Real.log r) ell (by simpa only [pow_one] using hpoly) hell
  have h₁' : (m : ℝ)*Real.log 2 ≤ γ*(ell : ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_right h₁ hlog₂.le
    convert hh using 1 <;> field_simp <;> ring
  have h₂' : B*Real.log r ≤ γ*(ell : ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_left h₂ hB.le
    convert hh using 1 <;> field_simp <;> ring
  calc
    _ = Real.exp ((m : ℝ)*Real.log 2+(ell : ℝ)*Real.log q) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log hq]
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [γ] at h₁' h₂'; nlinarith only [h₁',h₂'])

/-- The two integer halves of a group retain the lower power required
by uniform fixed-gap mixing. -/
theorem eventually_source_half_group_lengths :
    ∀ᶠ r : ℝ in atTop, ∀ ell : ℕ,
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      0 < ell/2 ∧ Real.exp ((96/100 : ℝ)*Real.log r) ≤ (ell/2 : ℕ) ∧
      Real.exp ((96/100 : ℝ)*Real.log r) ≤ ((ell-ell/2 : ℕ) : ℝ) := by
  filter_upwards [eventually_constant_power_margin 4 (96/100) (97/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))]
    with r h4 hL
  intro ell hell
  have hbase : (1:ℝ) ≤ Real.exp ((96/100 : ℝ)*Real.log r) := Real.one_le_exp_iff.mpr (by positivity)
  have h4' := h4.trans hell
  have hdiv : (ell : ℝ) ≤ 2*(ell/2 : ℕ)+1 := by
    have hh : ell ≤ 2*(ell/2)+1 := by omega
    exact_mod_cast hh
  have hlo : Real.exp ((96/100 : ℝ)*Real.log r) ≤ (ell/2 : ℕ) := by
    linarith only [h4',hdiv,hbase]
  have hpos : (0:ℝ) < (ell/2 : ℕ) := (Real.exp_pos _).trans_le hlo
  refine ⟨by exact_mod_cast hpos,hlo,?_⟩
  have hh : ell/2 ≤ ell-ell/2 := by omega
  exact hlo.trans (by exact_mod_cast hh)
end BinaryAdjacencyRank
