module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public import BinaryAdjacencyRank.AffineNeighborMeans
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- A Fourier estimate in an actual canonical trace cell bounds its
literal graph-neighbor fraction, with the graph's affine row constant. -/
theorem canonical_trace_cell_neighbor_fraction {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
    (i : ((Fin t ⊕ Fin h) ⊕ pattern.Q)) (α : Module.Dual (ZMod 2) D)
    (v : Fin N) (δ : ℝ)
    (hT : (traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α).Nonempty)
    (hFourier : |binaryFourier (canonicalBankRaw G data.X data.a data.ha)
      (traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α)
      (traceLinearForm G (canonicalBankDirection G data.X) v)| ≤ δ) :
    let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
    |(((T.filter (fun y => G.Adj v y)).card:ℝ)/T.card)-1/2| ≤ δ/2 := by
  classical
  let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
  have he (y : Fin N) (hy : y ∈ T) : G.Adj v y ↔
      traceLinearForm G (canonicalBankDirection G data.X) v
        (canonicalBankRaw G data.X data.a data.ha y)+traceConstant G data.a v=1 := by
    have hyX : y ∈ data.X := data.bank_subset i ((mem_traceCell _ _ _ _ _).mp hy).1
    rw [← adjacency_eq_trace_record G data.X data.a data.ha v y hyX]
    by_cases hadj : G.Adj v y <;> simp [SimpleGraph.adjMatrix_apply,hadj]
  have hfilter : T.filter (fun y => G.Adj v y)=T.filter (fun y =>
      traceLinearForm G (canonicalBankDirection G data.X) v
        (canonicalBankRaw G data.X data.a data.ha y)+traceConstant G data.a v=1) := by
    apply Finset.filter_congr
    intro y hy
    exact he y hy
  change |(((T.filter (fun y => G.Adj v y)).card:ℝ)/T.card)-1/2| ≤ δ/2
  rw [hfilter]
  exact physical_affine_neighbor_fraction (canonicalBankRaw G data.X data.a data.ha) T hT
    (traceLinearForm G (canonicalBankDirection G data.X) v) (traceConstant G data.a v) δ hFourier
end BinaryAdjacencyRank
