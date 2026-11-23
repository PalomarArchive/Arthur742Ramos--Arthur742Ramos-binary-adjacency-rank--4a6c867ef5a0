module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public import BinaryAdjacencyRank.PhysicalReserveDegrees
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Every actual canonical configuration and every reserve selector have
the exact prescribed reserve degrees and revealed main-degree decomposition.
The adjacency hypotheses are derived from the installed binary matrices. -/
theorem canonical_physical_reserve_degree_decomposition {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (x : canonicalReferenceConfigurations data) (s : pattern.R → pattern.Q) :
    (∀ a : pattern.R,
      (G.comap (Sum.elim (fun p => (x p).val) (fun a => data.reserve (s a)))).degree (.inr a)=
        (pattern.H.comap (Sum.map id s)).degree (.inr a)) ∧
    ∀ p : Fin t ⊕ Fin h,
      (G.comap (Sum.elim (fun p => (x p).val) (fun a => data.reserve (s a)))).degree (.inl p)=
        (G.comap (fun p => (x p).val)).degree p+(pattern.H.comap (Sum.map id s)).degree (.inl p) := by
  classical
  apply physical_reserve_degree_decomposition G pattern.H (fun p => (x p).val)
    data.reserve pattern.main_empty
  · intro p q
    have he := data.main_reserve_matrix p (x p).val (x p).property q
    have hadj : G.Adj (data.reserve q) (x p).val ↔ pattern.H.Adj (.inr q) (.inl p) := by
      by_cases hg : G.Adj (data.reserve q) (x p).val <;>
        by_cases hh : pattern.H.Adj (.inr q) (.inl p) <;>
        simp [SimpleGraph.adjMatrix_apply,hg,hh] at he ⊢
    exact (G.adj_comm _ _).trans (hadj.trans (pattern.H.adj_comm _ _))
  · intro q q'
    have he := data.reserve_matrix q q'
    by_cases hg : G.Adj (data.reserve q) (data.reserve q') <;>
      by_cases hh : pattern.H.Adj (.inr q) (.inr q') <;>
      simp [SimpleGraph.adjMatrix_apply,hg,hh] at he ⊢
end BinaryAdjacencyRank
