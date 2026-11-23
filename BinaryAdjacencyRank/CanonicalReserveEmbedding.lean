module

public import BinaryAdjacencyRank.ProtectedGraphEmbedding
public import BinaryAdjacencyRank.TraceMultiplicity

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Install a prescribed reserve graph in the canonical rank-dimensional
representation of the original graph. The row multiplicity bound is the
proved 2*reg(G), and all installed physical vertices are distinct. -/
theorem exists_canonical_reserve_embedding {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    let R := traceLinearForm G U
    ∀ (banks : ℕ → Finset (Fin N)) (S : Finset (Module.Dual (ZMod 2) U)), 0 ∈ S →
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (ε : ℕ → ℝ),
    (∀ k < n, banks k ⊆ X) → (∀ k < n, (banks k).Nonempty) →
    (∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) U),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D,
        |(2 : ℝ) ^ k * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k) →
    (∀ k < n,
      (((2 * reg G) * (2 ^ k * S.card ^ 2) * 2 ^ k : ℕ) : ℝ) <
        (1 - ε k) * ((banks k).card : ℝ)) →
    ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j) := by
  dsimp only
  intro banks S hS n H ε hsub hbank hmass hbudget
  apply exists_protected_graph_embedding G X (recenteredLabels (vertexLabel G) X a ha)
    (traceLinearForm G _) (traceConstant G a) _ banks S hS n (2 * reg G) H ε hsub hbank _ hmass hbudget
  · intro y x hx
    exact adjacency_eq_trace_record G X a ha y x hx
  · intro k hk L
    apply le_trans ?_ (trace_linear_class_card_le_twice_reg G X a ha L)
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hsub k hk hv.1, hv.2⟩

end BinaryAdjacencyRank
