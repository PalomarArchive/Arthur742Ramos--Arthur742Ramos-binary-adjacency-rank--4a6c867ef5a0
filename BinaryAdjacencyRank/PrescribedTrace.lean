module

public import BinaryAdjacencyRank.ProtectedExtension

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent row forms support any prescribed trace bits on their span. -/
theorem exists_prescribed_trace {I E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : I → E) (hli : LinearIndependent (ZMod 2) r) (bits : I → ZMod 2) :
    ∃ α : Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range r)),
      ∀ i, α ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩ = bits i := by
  let α := (Finsupp.linearCombination (ZMod 2) bits).comp hli.repr
  refine ⟨α, ?_⟩
  intro i
  change Finsupp.linearCombination (ZMod 2) bits (hli.repr ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩) = bits i
  rw [hli.repr_eq_single i _ rfl, Finsupp.linearCombination_single, one_smul]

end BinaryAdjacencyRank
