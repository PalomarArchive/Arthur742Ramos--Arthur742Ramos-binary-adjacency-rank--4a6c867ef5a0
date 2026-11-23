module
public import BinaryAdjacencyRank.RegisteredQuotientForms
public import BinaryAdjacencyRank.ProtectedSumsetCount
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Testing a sumset after restricting forms is exactly testing the
original protected sumset before restriction. -/
theorem linear_image_double_sumset_preimage {E F : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (R : E →ₗ[ZMod 2] F) (S : Set E) (x : E) :
    R x ∈ (R '' S)+(R '' S) ↔ x ∈ (R.ker : Set E)+S+S := by
  constructor
  · rintro ⟨y,⟨s,hs,rfl⟩,z,⟨t,ht,rfl⟩,he⟩
    have hker : x-s-t ∈ R.ker := by
      rw [LinearMap.mem_ker,map_sub,map_sub,sub_sub,← he,sub_self]
    refine ⟨(x-s-t)+s,⟨x-s-t,hker,s,hs,rfl⟩,t,ht,?_⟩
    abel
  · rintro ⟨y,⟨d,hd,s,hs,rfl⟩,t,ht,rfl⟩
    refine ⟨R s,⟨s,hs,rfl⟩,R t,⟨t,ht,rfl⟩,?_⟩
    rw [map_add,map_add,LinearMap.mem_ker.mp hd,zero_add]

/-- Surjective quotienting identifies the actual exceptional character
space with the quotient span used by the physical pivot bounds. -/
theorem registered_exceptional_span_identity {V B E F : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (π : V →ₗ[ZMod 2] B) (hπ : Function.Surjective π)
    (L : V →ₗ[ZMod 2] E) (R : E →ₗ[ZMod 2] F) (φ : B →ₗ[ZMod 2] F)
    (hφ : ∀ v, φ (π v) = R (L v)) (S : Set E) :
    Submodule.span (ZMod 2) {b : B | φ b ∈ (R '' S)+(R '' S)} =
      Submodule.span (ZMod 2) (π '' {v : V | L v ∈ (R.ker : Set E)+S+S}) := by
  congr 1
  ext b
  constructor
  · intro hb
    obtain ⟨v,rfl⟩ := hπ b
    exact ⟨v,(linear_image_double_sumset_preimage R S (L v)).mp (by rwa [← hφ v]),rfl⟩
  · rintro ⟨v,hv,rfl⟩
    change φ (π v) ∈ (R '' S)+(R '' S)
    rw [hφ]
    exact (linear_image_double_sumset_preimage R S (L v)).mpr hv

/-- For the protected annihilator restriction, its kernel is precisely
the protected form space; no extra exceptional forms are introduced. -/
theorem protected_restriction_kernel {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Module.Finite (ZMod 2) E]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) :
    D.dualCoannihilator.dualRestrict.ker = D := by
  rw [Submodule.dualRestrict_ker_eq_dualAnnihilator]
  exact Subspace.dualCoannihilator_dualAnnihilator_eq
end BinaryAdjacencyRank
