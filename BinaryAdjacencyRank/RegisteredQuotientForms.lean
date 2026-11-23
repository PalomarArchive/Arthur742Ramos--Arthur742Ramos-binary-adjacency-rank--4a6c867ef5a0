module
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Restriction to the protected row variation annihilator makes every
registered coefficient form vanish, so the physical forms descend to B. -/
theorem exists_registered_quotient_forms {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (K : Submodule (ZMod 2) V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (L : V →ₗ[ZMod 2] Module.Dual (ZMod 2) E)
    (hK : ∀ v ∈ K, L v ∈ D) :
    ∃ φ : (V ⧸ K) →ₗ[ZMod 2] Module.Dual (ZMod 2) D.dualCoannihilator,
      ∀ v x, φ (K.mkQ v) x = L v x.val := by
  let R : V →ₗ[ZMod 2] Module.Dual (ZMod 2) D.dualCoannihilator :=
    D.dualCoannihilator.dualRestrict.comp L
  have hker : K ≤ R.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    exact (Submodule.mem_dualCoannihilator x.val).mp x.property (L v) (hK v hv)
  exact ⟨K.liftQ R hker, fun _ _ => rfl⟩

/-- The quotient forms are unique: they are the actual restrictions of
physical coefficient combinations, independent of a chosen representative. -/
theorem registered_quotient_form_unique {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (K : Submodule (ZMod 2) V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (φ ψ : (V ⧸ K) →ₗ[ZMod 2] Module.Dual (ZMod 2) D.dualCoannihilator)
    (h : ∀ v x, φ (K.mkQ v) x = ψ (K.mkQ v) x) : φ = ψ := by
  apply LinearMap.ext
  intro b
  obtain ⟨v, rfl⟩ := K.mkQ_surjective b
  exact LinearMap.ext (fun x => h v x)
end BinaryAdjacencyRank
