module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Vanishing prescribed rows force the planned label sum into the
annihilator of the complete protected reserve span. -/
theorem protected_sum_annihilator_of_rows {R I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (B : LinearMap.BilinForm (ZMod 2) E) (f : R → E) (x : I → E)
    (S : Finset R)
    (hrows : ∀ r, (∑ i, B (f r) (x i)) + (∑ s ∈ S, B (f r) (f s)) = 0) :
    ∀ y ∈ Submodule.span (ZMod 2) (Set.range f),
      B y ((∑ i, x i) + ∑ s ∈ S, f s) = 0 := by
  have hgen (r : R) : B (f r) ((∑ i, x i) + ∑ s ∈ S, f s) = 0 := by
    rw [map_add, map_sum, map_sum]
    exact hrows r
  intro y hy
  refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hy
  · obtain ⟨r, rfl⟩ := hy
    exact hgen r
  · simp
  · intro u v _ _ hu hv
    rw [map_add B u v, LinearMap.add_apply, hu, hv, add_zero]
  · intro a u _ hu
    rw [map_smul B a u, LinearMap.smul_apply, hu, smul_zero]

/-- Compatibility is unchanged when the main representatives are changed
inside their prescribed individual protected trace cells. -/
theorem protected_sum_annihilator_of_fixed_traces {R I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (B : LinearMap.BilinForm (ZMod 2) E) (f : R → E) (x a : I → E)
    (S : Finset R) (htrace : ∀ r i, B (f r) (x i) = B (f r) (a i))
    (hrows : ∀ r, (∑ i, B (f r) (a i)) + (∑ s ∈ S, B (f r) (f s)) = 0) :
    ∀ y ∈ Submodule.span (ZMod 2) (Set.range f),
      B y ((∑ i, x i) + ∑ s ∈ S, f s) = 0 := by
  apply protected_sum_annihilator_of_rows B f x S
  intro r
  simpa only [htrace] using hrows r
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- The prescribed protected traces put the recentered sum target in the
actual coannihilator used by the trace-cell sampling law. -/
theorem protected_trace_sum_mem_coannihilator {R I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : R → Module.Dual (ZMod 2) E) (x : I → E) (w : E)
    (hrows : ∀ r, (∑ i, L r (x i)) + L r w = 0) :
    ((∑ i, x i) + w) ∈ (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hgen (r : R) : L r ((∑ i, x i) + w) = 0 := by
    rw [map_add, map_sum]
    exact hrows r
  refine Submodule.span_induction (fun φ hφ => ?_) ?_ ?_ ?_ hφ
  · obtain ⟨r, rfl⟩ := hφ
    exact hgen r
  · rfl
  · intro φ ψ _ _ hφ hψ
    change φ ((∑ i, x i) + w) + ψ ((∑ i, x i) + w) = 0
    rw [hφ, hψ, add_zero]
  · intro c φ _ hφ
    change c * φ ((∑ i, x i) + w) = 0
    rw [hφ, mul_zero]
end BinaryAdjacencyRank
