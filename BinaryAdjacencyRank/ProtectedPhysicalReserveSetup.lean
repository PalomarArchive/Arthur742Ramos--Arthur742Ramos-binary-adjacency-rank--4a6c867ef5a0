module
public import BinaryAdjacencyRank.MainRoleTracePrescription
public import BinaryAdjacencyRank.TraceMultiplicity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Install the reserve and prescribe all main trace cells in the same
physical banks and affine restriction. Reindexing the installation preserves
independence and protection, and every actual main-to-reserve bit is exact. -/
theorem exists_protected_physical_reserve_setup {P Q : Type*} [Fintype Q]
    {N : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (P ⊕ Q))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N))))
    (banks : P ⊕ Q → Finset (Fin N)) (hsub : ∀ i, banks i ⊆ X) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    ∀ S : Finset (Module.Dual (ZMod 2) U),
    (∀ (ρ : Fin (Fintype.card Q) → P ⊕ Q) (A : SimpleGraph (Fin (Fintype.card Q))),
      ∃ v : Fin (Fintype.card Q) → Fin N, Function.Injective v ∧
        (∀ i, v i ∈ banks (ρ i)) ∧
        LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
        IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
        ∀ i j, G.Adj (v i) (v j) ↔ A.Adj i j) →
    (∀ L : Q → Module.Dual (ZMod 2) U, LinearIndependent (ZMod 2) L →
      IsProtected (Submodule.span (ZMod 2) (Set.range L)) S → ∀ p α,
      (traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) α).Nonempty) →
    ∃ v : Q → Fin N, Function.Injective v ∧ (∀ q, v q ∈ banks (Sum.inr q)) ∧
      let L := fun q => traceLinearForm G U (v q)
      LinearIndependent (ZMod 2) L ∧ IsProtected (Submodule.span (ZMod 2) (Set.range L)) S ∧
      (∀ q r, G.adjMatrix (ZMod 2) (v q) (v r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) ∧
      ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
      ∃ x₀ : P → Fin N,
        (∀ p, x₀ p ∈ traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
        (∀ p, x₀ p ∈ banks (Sum.inl p)) ∧
        ∀ p x, x ∈ traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
          ∀ q, G.adjMatrix (ZMod 2) (v q) x=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p) := by
  classical
  dsimp only
  intro S hinstall hcells
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  obtain ⟨v,hv,hbank,hli,hprot,hadj⟩ := hinstall (fun i => Sum.inr (e.symm i))
    ((H.comap Sum.inr).comap e.symm)
  let vQ : Q → Fin N := fun q => v (e q)
  let L : Q → Module.Dual (ZMod 2) U := fun q => traceLinearForm G U (vQ q)
  have hliQ : LinearIndependent (ZMod 2) L := by
    exact hli.comp e e.injective
  have hrange : Set.range L = Set.range (fun i => traceLinearForm G U (v i)) := by
    ext φ
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨e q,hq⟩
    · rintro ⟨i,hi⟩
      refine ⟨e.symm i,?_⟩
      change traceLinearForm G U (v (e (e.symm i)))=φ
      rw [e.apply_symm_apply]
      exact hi
  have hprotQ : IsProtected (Submodule.span (ZMod 2) (Set.range L)) S := by rw [hrange]; exact hprot
  have hres (q r : Q) : G.Adj (vQ q) (vQ r) ↔ H.Adj (Sum.inr q) (Sum.inr r) := by
    have hh := hadj (e q) (e r)
    simpa only [SimpleGraph.comap_adj,e.symm_apply_apply] using hh
  obtain ⟨α,x₀,hx₀,hxbank,hbits⟩ := exists_main_role_trace_prescription L hliQ
    (fun q => traceConstant G a (vQ q))
    (fun q p => H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p)) u (fun p => banks (Sum.inl p))
    (hcells L hliQ hprotQ)
  refine ⟨vQ,hv.comp e.injective,?_,hliQ,hprotQ,?_,α,x₀,hx₀,hxbank,?_⟩
  · intro q
    simpa only [e.symm_apply_apply] using hbank (e q)
  · intro q r
    simp only [SimpleGraph.adjMatrix_apply,hres]
  · intro p x hx q
    have hxX : x ∈ X := hsub (Sum.inl p) ((mem_traceCell ..).mp hx).1
    rw [adjacency_eq_trace_record G X a ha (vQ q) x hxX]
    exact hbits p x hx q
end BinaryAdjacencyRank
