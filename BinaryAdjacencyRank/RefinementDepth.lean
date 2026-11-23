module

public import BinaryAdjacencyRank.RareClasses

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The node mass lower bound and the pivot-equation upper bound force
the refinement depth to be O(r log r / z), with explicit constants. -/
theorem refinement_depth_bound (C u z r : ℝ) (s : ℕ) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hnode : Real.exp (-C * r * Real.log r) *
      Real.exp (-(10 * Real.log r + u * z / 8)) ^ s ≤ Real.exp (-u * z * s)) :
    (s : ℝ) ≤ (2 * C * r * Real.log r) / (u * z) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add] at hnode
  have hlog := Real.exp_le_exp.mp hnode
  have hmul := mul_le_mul_of_nonneg_right hscale (by positivity : (0 : ℝ) ≤ s)
  apply (le_div_iff₀ (mul_pos hu hz)).mpr
  have hprod : 0 ≤ u * z * (s : ℝ) := mul_nonneg (mul_pos hu hz).le (by positivity)
  nlinarith only [hlog, hmul, hprod]

end BinaryAdjacencyRank
