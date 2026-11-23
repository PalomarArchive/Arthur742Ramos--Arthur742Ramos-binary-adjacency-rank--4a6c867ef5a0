module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public import BinaryAdjacencyRank.BinaryRepresentation
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Zero sum of the indexed physical labels forces every pulled-back
graph degree to be even. -/
theorem zero_sum_indexed_labels_even_degrees {N : ℕ} {A : Type*} [Fintype A]
    (G : SimpleGraph (Fin N)) (f : A → Fin N)
    (hzero : (∑ a, vertexLabel G (f a))=0) (a : A) :
    Even ((G.comap f).degree a) := by
  classical
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [(G.comap f).degree_eq_sum_if_adj (R := ZMod 2)]
  simp only [SimpleGraph.comap_adj,← SimpleGraph.adjMatrix_apply,adjacency_eq_labelForm]
  rw [← map_sum,hzero,map_zero]

/-- Every positive-mass canonical reference graph has even degrees. -/
theorem canonical_positive_reference_even_degrees {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (x : canonicalReferenceConfigurations data) (hpos : 0 < canonicalReferenceLaw data x) :
    ∀ p : (Fin t ⊕ Fin h) ⊕ pattern.R,
      Even ((G.comap (Sum.elim (fun p => (x p).val)
        (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree p) := by
  classical
  have hv : x ∈ canonicalReferenceValid data := by
    by_contra hn
    simp only [canonicalReferenceLaw,hn,ite_false,lt_self_iff_false] at hpos
  have hz := (Finset.mem_filter.mp hv).2
  apply zero_sum_indexed_labels_even_degrees
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hz

/-- A bijective reindexing preserves each actual physical graph degree. -/
theorem physical_degree_reindex {A B V : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph V) (f : B → V) (e : A ≃ B) (a : A) :
    (G.comap (f ∘ e)).degree a=(G.comap f).degree (e a) := by
  classical
  have h₁ := (G.comap (f ∘ e)).degree_eq_sum_if_adj (R := ℕ) a
  have h₂ := (G.comap f).degree_eq_sum_if_adj (R := ℕ) (e a)
  simp only [Nat.cast_id] at h₁ h₂
  rw [h₁,h₂]
  simpa only [Nat.cast_id,SimpleGraph.comap_adj,Function.comp_apply] using
    e.sum_comp (fun b => if G.Adj (f (e a)) (f b) then (1:ℕ) else 0)
end BinaryAdjacencyRank
