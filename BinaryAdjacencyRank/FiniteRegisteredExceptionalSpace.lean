module
public import BinaryAdjacencyRank.RegisteredExceptionalPreimage
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic finite spectral preimage is the actual protected
physical forbidden-sumset preimage in the coefficient quotient. -/
theorem finite_registered_exceptional_span_identity {V B E F : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
    (π : V →ₗ[ZMod 2] B) (hπ : Function.Surjective π)
    (L : V →ₗ[ZMod 2] E) (R : E →ₗ[ZMod 2] F)
    (D : Submodule (ZMod 2) E) (hker : R.ker = D) (φ : B →ₗ[ZMod 2] F)
    (hφ : ∀ v, φ (π v) = R (L v)) (S : Finset E) :
    Submodule.span (ZMod 2) {b : B | φ b ∈ (S.image R)+(S.image R)} =
      Submodule.span (ZMod 2) (π '' {v : V | L v ∈ (D : Set E).toFinset+S+S}) := by
  have hh := registered_exceptional_span_identity π hπ L R φ hφ (S : Set E)
  change Submodule.span (ZMod 2) {b : B | φ b ∈ (((S.image R)+(S.image R) : Finset F) : Set F)} =
    Submodule.span (ZMod 2) (π '' {v : V | L v ∈ (((D : Set E).toFinset+S+S : Finset E) : Set E)})
  simp only [Finset.coe_add,Finset.coe_image,Set.coe_toFinset]
  simpa only [hker] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic exceptional dimension therefore equals the physical
quotient-span dimension whose tails follow from independent pivots. -/
theorem finite_registered_exceptional_dimension_identity {V B E F : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
    (π : V →ₗ[ZMod 2] B) (hπ : Function.Surjective π)
    (L : V →ₗ[ZMod 2] E) (R : E →ₗ[ZMod 2] F)
    (D : Submodule (ZMod 2) E) (hker : R.ker = D) (φ : B →ₗ[ZMod 2] F)
    (hφ : ∀ v, φ (π v) = R (L v)) (S : Finset E) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {b : B | φ b ∈ (S.image R)+(S.image R)}) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (π '' {v : V | L v ∈ (D : Set E).toFinset+S+S})) := by
  exact congrArg (fun T : Submodule (ZMod 2) B => Module.finrank (ZMod 2) T)
    (finite_registered_exceptional_span_identity π hπ L R D hker φ hφ S)
end BinaryAdjacencyRank
