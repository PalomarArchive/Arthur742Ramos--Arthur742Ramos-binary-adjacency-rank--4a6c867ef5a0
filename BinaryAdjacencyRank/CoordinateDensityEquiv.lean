module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- A physical coordinate exposure density passes through any exact
coordinate equivalence, with the same relative error and product weight. -/
theorem finite_coordinate_density_equiv {C P Ω A : Type*}
    [Fintype C] [Fintype P] [DecidableEq Ω] [DecidableEq A]
    (μ : P → Ω → ℝ) (ν : C → ℝ) (f : C → P → Ω) (ρ : ℝ)
    (hpoint : ∀ ω : P → Ω,
      (1-ρ)*(∏ p, μ p (ω p)) ≤ (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤ (1+ρ)*(∏ p, μ p (ω p)))
    (e : (P → Ω) ≃ A) (a : A) :
    |(∑ c, if e (f c)=a then ν c else 0)-(∏ p, μ p (e.symm a p))| ≤
      ρ*(∏ p, μ p (e.symm a p)) := by
  classical
  have hevent (c : C) : e (f c)=a ↔ f c=e.symm a := e.apply_eq_iff_eq_symm_apply
  have hh := hpoint (e.symm a)
  simp_rw [← hevent] at hh
  apply abs_le.mpr
  constructor <;> linarith only [hh.1,hh.2]
end BinaryAdjacencyRank
