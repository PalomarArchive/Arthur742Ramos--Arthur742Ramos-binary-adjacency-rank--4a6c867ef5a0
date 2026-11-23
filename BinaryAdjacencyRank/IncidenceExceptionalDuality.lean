module
public import BinaryAdjacencyRank.FiniteRegisteredExceptionalSpace
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- Every quotient-valued family of physical forms has its literal
incidence map into the dual quotient, and its dual is the original family. -/
theorem exists_transposed_incidence_map {Q U : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup U] [Module (ZMod 2) U]
    (φ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) U) :
    ∃ A : U →ₗ[ZMod 2] Module.Dual (ZMod 2) Q,
      (∀ x q, A x q = φ q x) ∧
      (∀ q, ((Module.evalEquiv (ZMod 2) Q) q).comp A = φ q) := by
  letI : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := binaryScalarSmulCommClass
  refine ⟨φ.flip,fun _ _ => rfl,?_⟩
  intro q
  apply LinearMap.ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient/row duality transports the actual exceptional character
span, preserving the dimension used in the candidate tails. -/
theorem incidence_character_exceptional_span {Q U R : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup R] [Module (ZMod 2) R]
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R) (A : U →ₗ[ZMod 2] R)
    (φ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) U)
    (hA : ∀ q, (e q).comp A = φ q) (S : Set (Module.Dual (ZMod 2) U)) :
    Submodule.span (ZMod 2) {ψ : Module.Dual (ZMod 2) R | ψ.comp A ∈ S+S} =
      (Submodule.span (ZMod 2) {q : Q | φ q ∈ S+S}).map e.toLinearMap := by
  rw [Submodule.map_span]
  congr 1
  ext ψ
  constructor
  · intro hψ
    obtain ⟨q,rfl⟩ := e.surjective ψ
    exact ⟨q,by
      change (e q).comp A ∈ S+S at hψ
      change φ q ∈ S+S
      rwa [hA q] at hψ,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    change (e q).comp A ∈ S+S
    rwa [hA q]

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional row-character dimension is exactly the quotient
coefficient dimension, including every registered relation. -/
theorem incidence_character_exceptional_dimension {Q U R : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup R] [Module (ZMod 2) R]
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R) (A : U →ₗ[ZMod 2] R)
    (φ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) U)
    (hA : ∀ q, (e q).comp A = φ q) (S : Set (Module.Dual (ZMod 2) U)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {ψ : Module.Dual (ZMod 2) R | ψ.comp A ∈ S+S}) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {q : Q | φ q ∈ S+S}) := by
  rw [incidence_character_exceptional_span e A φ hA S]
  exact e.finrank_map_eq _

set_option backward.isDefEq.respectTransparency false in
/-- Pairing two incidence maps corresponds to adding the two coefficient
forms, with the complete product coefficient space as character index. -/
theorem exists_paired_incidence_coefficient_duality {Q U R : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup R] [Module (ZMod 2) R]
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (A B : U →ₗ[ZMod 2] R) (φ χ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) U)
    (hA : ∀ q, (e q).comp A = φ q) (hB : ∀ q, (e q).comp B = χ q) :
    ∃ ep : (Q × Q) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (R × R),
      ∀ q q', (ep (q,q')).comp (A.prod B) = φ q+χ q' := by
  let ep := (e.prodCongr e).trans (Module.dualProdDualEquivDual (ZMod 2) R R)
  refine ⟨ep,?_⟩
  intro q q'
  apply LinearMap.ext
  intro x
  change e q (A x)+e q' (B x) = (φ q) x+(χ q') x
  have h₁ := LinearMap.congr_fun (hA q) x
  have h₂ := LinearMap.congr_fun (hB q') x
  exact congrArg₂ (fun a b : ZMod 2 => a+b) h₁ h₂
end BinaryAdjacencyRank
