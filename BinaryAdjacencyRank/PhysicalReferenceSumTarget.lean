module
public import BinaryAdjacencyRank.PhysicalReserveCompatibility
public import BinaryAdjacencyRank.BinaryAffineSum
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The calibrated selected parity and completed literal reserve rows
place the physical reference sum target in the precise protected
coannihilator of the recentered trace-cell law. -/
theorem physical_reference_sum_target_mem {P Q E : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    [AddCommGroup E] [Module (ZMod 2) E]
    (G : SimpleGraph (P ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (U : Submodule (ZMod 2) E) (a : E) (f : Q → E) (x : P → E) (R : Finset Q)
    (L : Q → Module.Dual (ZMod 2) U) (hL : ∀ q y, L q y = B (f q) y.val)
    (hparity : Even (Fintype.card P+R.card))
    (hx : ∀ p, x p-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q p, B (f q) (x p) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))
    (hreserve : ∀ q r, B (f q) (f r) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    ∃ w : U, w.val = (∑ p, x p)+∑ q ∈ R, f q ∧
      w ∈ (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator := by
  have hw := binary_even_main_reserve_sum_mem U a x f R hparity hx hf
  let w : U := ⟨(∑ p, x p)+∑ q ∈ R, f q,hw⟩
  have hcompat := physical_reserve_sum_compatibility G B f x R hrows hmain hreserve
  have hgen (q : Q) : L q w = 0 := by
    rw [hL]
    exact hcompat (f q) (Submodule.subset_span (Set.mem_range_self q))
  refine ⟨w,rfl,?_⟩
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  refine Submodule.span_induction (fun φ hφ => ?_) ?_ ?_ ?_ hφ
  · obtain ⟨q,rfl⟩ := hφ
    exact hgen q
  · rfl
  · intro φ ψ _ _ hφ hψ
    change φ w+ψ w = 0
    rw [hφ,hψ,add_zero]
  · intro c φ _ hφ
    change c*φ w = 0
    rw [hφ,mul_zero]
end BinaryAdjacencyRank
