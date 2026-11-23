module
public import BinaryAdjacencyRank.RegisteredClassMass
public import BinaryAdjacencyRank.RefinementDepth
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source depth estimate applies to actual physical registered
classes, using the proved joint affine-equation probability bound. -/
theorem registered_class_refinement_depth_bound (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (C u z r : ℝ) (hu : 0 < u) (hz : 0 < z)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin m → Ω)) (g : (Fin m → ZMod 2) → E)
    (hregistered : ∀ ω ∈ S, ∀ c ∈ K, (∑ j, c j • f j (ω j)) = g c)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hnode : Real.exp (-C * r * Real.log r) *
      Real.exp (-(10 * Real.log r + u * z / 8)) ^ Module.finrank (ZMod 2) K ≤
        ∑ ω ∈ S, ∏ j, μ j (ω j)) :
    (Module.finrank (ZMod 2) K : ℝ) ≤ (2 * C * r * Real.log r) / (u * z) := by
  have hm := registered_linear_class_mass_bound m μ hμ hmass f (Real.exp (-u * z)) hbound K S g hregistered
  have heq : Real.exp (-u * z) ^ Module.finrank (ZMod 2) K =
      Real.exp (-u * z * Module.finrank (ZMod 2) K) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at hm
  exact refinement_depth_bound C u z r _ hu hz hscale (hnode.trans hm)

/-- The quantitative depth bound also gives a uniform lower bound for
every retained terminal class after one final remainder threshold. -/
theorem terminal_class_mass_lower_bound (C u z r mass : ℝ) (d : ℕ)
    (hC : 10 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hdepth : (d : ℝ) ≤ (2 * C * r * Real.log r) / (u * z))
    (hmass : Real.exp (-10 * Real.log r) *
      (Real.exp (-C * r * Real.log r) * Real.exp (-(10 * Real.log r + u * z / 8)) ^ d) ≤ mass) :
    Real.exp (-3 * C * r * Real.log r) ≤ mass := by
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hdepth' := (le_div_iff₀ (mul_pos hu hz)).mp hdepth
  have hd₀ : (0 : ℝ) ≤ d := by positivity
  have hscale' := mul_le_mul_of_nonneg_right hscale hd₀
  have hCr : 10 ≤ C * r := by nlinarith only [hC, hr]
  have hextra := mul_le_mul_of_nonneg_right hCr hlog
  have hcost : 10 * Real.log r + C * r * Real.log r +
      (d : ℝ) * (10 * Real.log r + u * z / 8) ≤ 3 * C * r * Real.log r := by
    nlinarith only [hdepth', hscale', hextra, hlog]
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add] at hmass
  have he : Real.exp (-3 * C * r * Real.log r) ≤
      Real.exp (-10 * Real.log r + (-C * r * Real.log r +
        (d : ℝ) * -(10 * Real.log r + u * z / 8))) :=
    Real.exp_le_exp.mpr (by linarith only [hcost])
  exact he.trans hmass
end BinaryAdjacencyRank
