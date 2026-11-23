module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Splitting actual physical roles into two blocks gives exactly the
sum-conditioned reference law on their dependent physical cell products.
The fixed reserve label sum is retained in the compatibility target. -/
theorem canonical_reference_role_split {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    {A B : Type*} [Fintype A] [Fintype B]
    (e : A ⊕ B ≃ (Fin t ⊕ Fin h)) :
    ∃ split : canonicalReferenceConfigurations data ≃
        ((∀ a : A, canonicalMainCell data (e (.inl a))) ×
         (∀ b : B, canonicalMainCell data (e (.inr b)))),
      (∀ x a, (split x).1 a=x (e (.inl a))) ∧
      (∀ x b, (split x).2 b=x (e (.inr b))) ∧
      ∀ y, canonicalReferenceLaw data (split.symm y)=
        if (∑ a, vertexLabel G (y.1 a).val)+(∑ b, vertexLabel G (y.2 b).val)=
            -(∑ q : pattern.R, vertexLabel G (data.reserve (pattern.baseline q)))
        then 1/((canonicalReferenceValid data).card:ℝ) else 0 := by
  classical
  let C := fun p : Fin t ⊕ Fin h => ↥(canonicalMainCell data p)
  let split := (Equiv.piCongrLeft C e).symm.trans
    (Equiv.sumPiEquivProdPi (fun p : A ⊕ B => C (e p)))
  have hl (x : canonicalReferenceConfigurations data) (a : A) : (split x).1 a=x (e (.inl a)) := rfl
  have hr (x : canonicalReferenceConfigurations data) (b : B) : (split x).2 b=x (e (.inr b)) := rfl
  refine ⟨split,hl,hr,?_⟩
  intro y
  have hli (a : A) : split.symm y (e (.inl a))=y.1 a := by
    simpa only [split.apply_symm_apply] using (hl (split.symm y) a).symm
  have hri (b : B) : split.symm y (e (.inr b))=y.2 b := by
    simpa only [split.apply_symm_apply] using (hr (split.symm y) b).symm
  have hsum : (∑ p, vertexLabel G (split.symm y p).val)=
      (∑ a, vertexLabel G (y.1 a).val)+(∑ b, vertexLabel G (y.2 b).val) := by
    rw [← e.sum_comp (fun p => vertexLabel G (split.symm y p).val),Fintype.sum_sum_type]
    simp_rw [hli,hri]
  have hmem : split.symm y ∈ canonicalReferenceValid data ↔
      (∑ a, vertexLabel G (y.1 a).val)+(∑ b, vertexLabel G (y.2 b).val)=
        -(∑ q : pattern.R, vertexLabel G (data.reserve (pattern.baseline q))) := by
    simp only [canonicalReferenceValid,Finset.mem_filter,Finset.mem_univ,true_and]
    change ((∑ p, vertexLabel G (split.symm y p).val)+
      ∑ q : pattern.R, vertexLabel G (data.reserve (pattern.baseline q))=0) ↔ _
    rw [hsum,add_eq_zero_iff_eq_neg]
  change (if split.symm y ∈ canonicalReferenceValid data then _ else _) = _
  simp only [hmem]
end BinaryAdjacencyRank
