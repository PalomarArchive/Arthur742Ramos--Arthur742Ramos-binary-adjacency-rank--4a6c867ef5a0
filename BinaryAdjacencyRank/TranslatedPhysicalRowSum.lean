module
public import BinaryAdjacencyRank.PhysicalReferenceMarginal
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Original physical row-sum conditioning is exactly translated parallel
space conditioning, with the prescribed target and all row centers retained. -/
theorem translated_physical_row_sum_iff {I W E : Type*} [Fintype I]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I → Type*} (raw : ∀ i, X i → E) (base : I → E) (row : ∀ i, X i → W)
    (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (target : E) (w : W) (hw : j w=target-∑ i, base i) (x : ∀ i, X i) :
    (∑ i, raw i (x i))=target ↔ (∑ i, row i (x i))=w := by
  have hsum : j (∑ i, row i (x i))=(∑ i, raw i (x i))-(∑ i, base i) := by
    rw [map_sum]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib]
  constructor
  · intro h
    apply hj
    rw [hsum,hw,h]
  · intro h
    have hh := congrArg j h
    rw [hsum,hw] at hh
    calc
      _ = ((∑ i, raw i (x i))-(∑ i, base i))+(∑ i, base i) := by abel
      _ = (target-(∑ i, base i))+(∑ i, base i) := by rw [hh]
      _ = _ := by abel
end BinaryAdjacencyRank
