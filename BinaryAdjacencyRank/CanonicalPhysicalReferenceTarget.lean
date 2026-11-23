module
public import BinaryAdjacencyRank.CanonicalReserveData
public import BinaryAdjacencyRank.PhysicalReferenceSumTarget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The installed reserve forces compatibility of the actual physical
zero-sum target for every choice of centers in its prescribed main cells. -/
theorem canonical_physical_reference_target {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (base : Fin t ⊕ Fin h → Fin N)
    (hbase : ∀ p, base p ∈ traceCell (canonicalBankRaw G data.X data.a data.ha)
      (data.B (.inl p)) (canonicalReserveSpan G data.X data.reserve) (data.α p)) :
    let U := canonicalBankDirection G data.X
    let W := (canonicalReserveSpan G data.X data.reserve).dualCoannihilator
    ∃ w : W, (U.subtype.comp W.subtype) w=
      (∑ p, vertexLabel G (base p))+∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a)) := by
  classical
  let U := canonicalBankDirection G data.X
  let D := canonicalReserveSpan G data.X data.reserve
  let R : Finset pattern.Q := Finset.univ.image pattern.baseline
  have hbasex (p) : base p ∈ data.X := data.bank_subset (.inl p)
    ((mem_traceCell _ _ _ _ _).mp (hbase p)).1
  have hresx (q) : data.reserve q ∈ data.X := data.bank_subset (.inr q) (data.reserve_bank q)
  have hparity : Even (Fintype.card (Fin t ⊕ Fin h)+R.card) := by
    simpa only [R,Finset.card_image_of_injective _ pattern.baseline_injective,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Nat.add_comm t h] using pattern.selected_even
  obtain ⟨w,hw,hann⟩ := physical_reference_sum_target_mem pattern.H (labelForm G) U data.a
    (fun q => vertexLabel G (data.reserve q)) (fun p => vertexLabel G (base p)) R
    (fun q => traceLinearForm G U (data.reserve q)) (fun _ _ => rfl) hparity
    (fun p => AffineSubspace.vsub_mem_direction
      (subset_affineSpan (ZMod 2) _ ⟨base p,hbasex p,rfl⟩) data.ha)
    (fun q _ => AffineSubspace.vsub_mem_direction
      (subset_affineSpan (ZMod 2) _ ⟨data.reserve q,hresx q,rfl⟩) data.ha)
    pattern.baseline_row_zero
    (fun q p => (adjacency_eq_labelForm G _ _).symm.trans (data.main_reserve_matrix p (base p) (hbase p) q))
    (fun q q' => (adjacency_eq_labelForm G _ _).symm.trans (data.reserve_matrix q q'))
  refine ⟨⟨w,hann⟩,?_⟩
  change w.val = _
  rw [hw]
  congr 1
  dsimp only [R]
  rw [Finset.sum_image]
  exact fun a _ b _ he => pattern.baseline_injective he
end BinaryAdjacencyRank
