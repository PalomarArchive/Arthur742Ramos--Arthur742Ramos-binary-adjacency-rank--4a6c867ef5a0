module
public import BinaryAdjacencyRank.ProtectedSumCompatibility
public import BinaryAdjacencyRank.FreeEdgeParity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The completed candidate row sum over the actual selected baseline
splits into all main positions and the selected reserve vertices. -/
theorem reserve_baseline_adjacency_sum {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (G : SimpleGraph (P ⊕ Q)) (R : Finset Q) (q : Q) :
    (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) =
      (∑ p : P, G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))+
        ∑ r ∈ R, G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r) := by
  classical
  have hd : Disjoint (Finset.univ.image (Sum.inl : P → P ⊕ Q)) (R.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r,_,h⟩ := Finset.mem_image.mp hy
    cases h
  rw [Finset.sum_union hd,Finset.sum_image,Finset.sum_image]
  · intro a _ b _ h
    exact Sum.inr_injective h
  · intro a _ b _ h
    exact Sum.inl_injective h

/-- Installing the reserve graph and prescribing its literal main
incidences turn the completed graph row parities into protected physical
sum compatibility for every candidate reserve label. -/
theorem physical_reserve_sum_compatibility {P Q E : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] [AddCommGroup E] [Module (ZMod 2) E]
    (G : SimpleGraph (P ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (f : Q → E) (x : P → E) (R : Finset Q)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q p, B (f q) (x p) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))
    (hreserve : ∀ q r, B (f q) (f r) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    ∀ y ∈ Submodule.span (ZMod 2) (Set.range f), B y ((∑ p, x p)+∑ q ∈ R, f q) = 0 := by
  apply protected_sum_annihilator_of_rows B f x R
  intro q
  simpa only [reserve_baseline_adjacency_sum,hmain,hreserve] using hrows q
end BinaryAdjacencyRank
