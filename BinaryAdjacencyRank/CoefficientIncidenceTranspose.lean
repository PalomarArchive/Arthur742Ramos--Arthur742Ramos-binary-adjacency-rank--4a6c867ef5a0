module
public import BinaryAdjacencyRank.IncidenceExceptionalDuality
public import BinaryAdjacencyRank.RegisteredQuotientForms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A specified coefficient/row duality realizes every quotient family of
forms as a unique literal incidence map into that row space. -/
theorem exists_incidence_map_of_coefficient_duality {Q U R : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup R] [Module (ZMod 2) R]
    [Module.Finite (ZMod 2) R]
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (φ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) U) :
    ∃ A : U →ₗ[ZMod 2] R, ∀ q x, e q (A x) = φ q x := by
  let E : R ≃ₗ[ZMod 2] Module.Dual (ZMod 2) Q := (Module.evalEquiv (ZMod 2) R).trans e.dualMap
  letI : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := binaryScalarSmulCommClass
  let A := E.symm.toLinearMap.comp φ.flip
  refine ⟨A,?_⟩
  intro q x
  have hh : E (A x) = φ.flip x := E.apply_symm_apply (φ.flip x)
  exact LinearMap.congr_fun hh q

/-- Registered raw physical forms therefore define the actual incidence
map into any chosen row coannihilator dual to their coefficient quotient. -/
theorem exists_registered_incidence_map_of_duality {C V R : Type*}
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    (K : Submodule (ZMod 2) C)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (e : (C ⧸ K) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (L : C →ₗ[ZMod 2] Module.Dual (ZMod 2) V) (hK : ∀ c ∈ K, L c ∈ D) :
    ∃ A : D.dualCoannihilator →ₗ[ZMod 2] R,
      ∀ c x, e (K.mkQ c) (A x) = L c x.val := by
  obtain ⟨φ,hφ⟩ := exists_registered_quotient_forms K D L hK
  obtain ⟨A,hA⟩ := exists_incidence_map_of_coefficient_duality e φ
  exact ⟨A,fun c x => (hA (K.mkQ c) x).trans (hφ c x)⟩
end BinaryAdjacencyRank
