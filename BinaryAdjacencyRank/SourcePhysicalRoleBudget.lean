module
public import BinaryAdjacencyRank.UniformSourceConstructionBudgets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Source main and reserve role counts fit the same polynomial bank
partition and protected reserve dimension used in the physical graph setup. -/
theorem source_physical_role_budget (r z main reserve b : ℝ)
    (hr : 4 ≤ r) (hb : b ≤ 1/10000)
    (hz : Real.exp ((1-b)*Real.log r) ≤ z)
    (hmain : main ≤ 3*r) (hreserve : reserve ≤ Real.exp ((85/100:ℝ)*Real.log r)) :
    main+reserve ≤ z^4 ∧ reserve ≤ Real.exp ((9/10:ℝ)*Real.log z) := by
  have hrpos : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hL : 0 ≤ Real.log r := Real.log_nonneg hr₁
  have hres : reserve ≤ r := by
    have hh : Real.exp ((85/100:ℝ)*Real.log r) ≤ Real.exp (Real.log r) :=
      Real.exp_le_exp.mpr (by nlinarith only [hL])
    exact hreserve.trans (by rwa [Real.exp_log hrpos] at hh)
  have hroot : Real.sqrt r ≤ z := by
    have hh : Real.exp ((1/2:ℝ)*Real.log r) ≤ Real.exp ((1-b)*Real.log r) :=
      Real.exp_le_exp.mpr (by nlinarith only [hb,hL])
    have he : Real.exp ((1/2:ℝ)*Real.log r)=Real.sqrt r := by
      rw [show (1/2:ℝ)*Real.log r=Real.log r/2 by ring,Real.exp_half,Real.exp_log hrpos]
    rw [he] at hh
    exact hh.trans hz
  have hz₀ : 0 ≤ z := (Real.sqrt_nonneg _).trans hroot
  have hzsq : r ≤ z^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg r) hroot 2
    rwa [Real.sq_sqrt hrpos.le] at hh
  have hzfour : r^2 ≤ z^4 := by
    have hh := pow_le_pow_left₀ hrpos.le hzsq 2
    simpa only [← pow_mul] using hh
  refine ⟨?_,source_trace_dimension_from_role_count r z reserve b hr₁ hb hz hreserve⟩
  have hlinear : main+reserve ≤ 4*r := by linarith only [hmain,hres]
  have hquad : 4*r ≤ r^2 := by nlinarith only [hr,mul_nonneg hrpos.le (show 0 ≤ r-4 by linarith only [hr])]
  exact hlinear.trans (hquad.trans hzfour)
end BinaryAdjacencyRank
