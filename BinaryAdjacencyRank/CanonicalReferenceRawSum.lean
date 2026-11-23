module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The actual selected parity cancels every affine-center contribution.
Thus the literal physical zero-sum reference event is exactly zero sum
of the canonical raw labels, including the baseline reserve. -/
theorem canonical_reference_valid_iff_raw_sum_zero {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (x : canonicalReferenceConfigurations data) :
    x ∈ canonicalReferenceValid data ↔
      (∑ p, canonicalBankRaw G data.X data.a data.ha (x p).val)+
        (∑ q : pattern.R, canonicalBankRaw G data.X data.a data.ha
          (data.reserve (pattern.baseline q)))=0 := by
  classical
  let U := canonicalBankDirection G data.X
  let raw := canonicalBankRaw G data.X data.a data.ha
  have hx (p) : (x p).val ∈ data.X := data.bank_subset (.inl p)
    ((mem_traceCell _ _ _ _ _).mp (x p).property).1
  have hq (q : pattern.R) : data.reserve (pattern.baseline q) ∈ data.X :=
    data.bank_subset (.inr (pattern.baseline q)) (data.reserve_bank (pattern.baseline q))
  have hraw (v : Fin N) (hv : v ∈ data.X) : (raw v : LabelSpace G)=vertexLabel G v-data.a := by
    simp only [raw,canonicalBankRaw,recenteredLabels,dif_pos hv]
  have hparity : Even (Fintype.card (Fin t ⊕ Fin h)+Fintype.card pattern.R) := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_comm t h] using pattern.selected_even
  have hc : ((Fintype.card (Fin t ⊕ Fin h)+Fintype.card pattern.R:ℕ):ZMod 2)=0 :=
    ZMod.natCast_eq_zero_iff_even.mpr hparity
  have hsmul : (Fintype.card (Fin t ⊕ Fin h)+Fintype.card pattern.R) • data.a=0 := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod 2),hc,zero_smul]
  have hrawp (p) : (raw (x p).val : LabelSpace G)=vertexLabel G (x p).val-data.a := hraw _ (hx p)
  have hrawq (q : pattern.R) : (raw (data.reserve (pattern.baseline q)) : LabelSpace G)=
      vertexLabel G (data.reserve (pattern.baseline q))-data.a := hraw _ (hq q)
  have hsum : U.subtype ((∑ p, raw (x p).val)+
      (∑ q : pattern.R, raw (data.reserve (pattern.baseline q))))=
      (∑ p, vertexLabel G (x p).val)+(∑ q : pattern.R, vertexLabel G (data.reserve (pattern.baseline q))) := by
    rw [map_add,map_sum,map_sum]
    change (∑ p, (raw (x p).val : LabelSpace G))+
      (∑ q : pattern.R, (raw (data.reserve (pattern.baseline q)) : LabelSpace G))=_
    simp_rw [hrawp,hrawq]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ]
    rw [sub_add_sub_comm,← add_nsmul,hsmul,sub_zero]
  simp only [canonicalReferenceValid,Finset.mem_filter,Finset.mem_univ,true_and]
  change _ ↔ (∑ p, raw (x p).val)+(∑ q : pattern.R, raw (data.reserve (pattern.baseline q)))=0
  rw [← hsum]
  exact U.subtype_injective.eq_iff' (map_zero U.subtype)
end BinaryAdjacencyRank
