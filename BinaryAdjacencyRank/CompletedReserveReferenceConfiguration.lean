module
public import BinaryAdjacencyRank.PhysicalReferenceSumTarget
public import BinaryAdjacencyRank.PhysicalReferenceCompletion
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The same completed reserve, prescribed physical incidence bits and
translated main trace cells give a positive actual reference configuration.
Both physical completion-probability bounds retain the moment normalization. -/
theorem completed_reserve_reference_configuration {I J Q E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Fintype Q]
    [AddCommGroup E] [Module (ZMod 2) E]
    (H : SimpleGraph ((I ⊕ J) ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (U : Submodule (ZMod 2) E) (a : E) (f : Q → E) (base : I ⊕ J → E) (R : Finset Q)
    (L : Q → Module.Dual (ZMod 2) U) (hL : ∀ q y, L q y=B (f q) y.val)
    (hparity : Even (Fintype.card (I ⊕ J)+R.card))
    (hbase : ∀ i, base i-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (I ⊕ J) → (I ⊕ J) ⊕ Q)) ∪ R.image Sum.inr),
      H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q i, B (f q) (base i)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl i))
    (hreserve : ∀ q r, B (f q) (f r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    let W := (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator
    ∀ [Fintype (Module.Dual (ZMod 2) W)] {X : I ⊕ J → Type*}
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (raw : ∀ i, X i → E) (row : ∀ i, X i → W)
      (hrow : ∀ i x, ((row i x).val:U).val=raw i x-base i) (E₀ g ε : ℝ),
      (∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
        |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
          Fintype.card I ≤ Real.exp E₀) →
      (∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
        |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g)) →
      Real.exp (E₀-g*Fintype.card J) ≤ ε → ε < 1 →
      (Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).Nonempty ∧
        (1-ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).card:ℝ)/
            Fintype.card (∀ i, X i) ∧
        ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).card:ℝ)/
            Fintype.card (∀ i, X i) ≤ (1+ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) := by
  classical
  dsimp only
  intro instDual X instX instNonempty raw row hrow E₀ g ε hmoment hgap hmix hε
  obtain ⟨w₀,hw₀,hann⟩ := physical_reference_sum_target_mem H B U a f base R L hL hparity
    hbase hf hrows hmain hreserve
  let W := (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator
  let j : W →ₗ[ZMod 2] E := U.subtype.comp W.subtype
  have hj : Function.Injective j := U.subtype_injective.comp W.subtype_injective
  let w : W := ⟨w₀,hann⟩
  have hw : j w=(∑ i, base i)+(∑ q ∈ R, f q) := hw₀
  have hrow' (i) (x : X i) : j (row i x)=raw i x-base i := hrow i x
  exact physical_reference_completion_of_moments j hj raw base (∑ q ∈ R, f q) row hrow'
    w hw E₀ g ε hmoment hgap hmix hε
end BinaryAdjacencyRank
