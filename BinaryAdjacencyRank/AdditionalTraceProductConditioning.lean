module
public import BinaryAdjacencyRank.SupTraceCellConditioning
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning every physical row on its additional registered trace
is exactly a product of the enlarged protected trace cells. All physical
vertices, hence all incidence entries and original label sums, are retained. -/
theorem exists_additional_trace_product_equiv {I V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : I → Finset V)
    (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : I → Module.Dual (ZMod 2) D) (β : I → Module.Dual (ZMod 2) H) (x₀ : I → V)
    (hD : ∀ i, x₀ i ∈ traceCell f (B i) D (α i))
    (hH : ∀ i, x₀ i ∈ traceCell f (B i) H (β i)) :
    ∃ e : {x : ∀ i, traceCell f (B i) D (α i) //
        ∀ i, restrictedEvaluation H (f (x i).val)=β i} ≃
      (∀ i, traceCell f (B i) (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f (x₀ i)))),
      ∀ x i, (e x i).val=(x.val i).val := by
  classical
  choose ei hei using (fun i => exists_additional_trace_cell_equiv f (B i) D H (α i) (β i)
    (x₀ i) (hD i) (hH i))
  let e := Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight ei)
  refine ⟨e,?_⟩
  intro x i
  exact hei i ⟨x.val i,x.property i⟩

/-- Events expressed in actual physical row vertices have identical
cardinality after the additional-trace product equivalence. This includes
the original zero-sum event and the packet replacement failure event. -/
theorem physical_product_equiv_event_card {I V : Type*}
    [Fintype I] [DecidableEq I] (A B : I → Finset V)
    (e : (∀ i, A i) ≃ (∀ i, B i))
    (he : ∀ x i, (e x i).val=(x i).val) (P : (I → V) → Prop) :
    (Finset.univ.filter (fun x : ∀ i, A i => P (fun i => (x i).val))).card=
      (Finset.univ.filter (fun y : ∀ i, B i => P (fun i => (y i).val))).card := by
  classical
  have hP (x : ∀ i, A i) : P (fun i => (e x i).val) ↔ P (fun i => (x i).val) := by simp_rw [he]
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP x).mpr (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply y⟩
    apply (hP (e.symm y)).mp
    simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hy).2
end BinaryAdjacencyRank
