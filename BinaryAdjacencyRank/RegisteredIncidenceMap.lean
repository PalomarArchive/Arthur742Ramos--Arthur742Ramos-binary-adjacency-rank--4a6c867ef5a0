module
public import BinaryAdjacencyRank.RegisteredQuotientForms
public import BinaryAdjacencyRank.IncidenceExceptionalDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Registered physical combinations define an actual incidence row in
the dual coefficient quotient, with every original coefficient evaluation
and protected row variation preserved exactly. -/
theorem exists_registered_physical_incidence_map {C V : Type*}
    [AddCommGroup C] [Module (ZMod 2) C] [Module.Finite (ZMod 2) C]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) C)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : C →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hK : ∀ c ∈ K, L c ∈ D) :
    ∃ A : D.dualCoannihilator →ₗ[ZMod 2] Module.Dual (ZMod 2) (C ⧸ K),
      ∀ c x, A x (K.mkQ c) = L c x.val := by
  obtain ⟨φ,hφ⟩ := exists_registered_quotient_forms K D L hK
  obtain ⟨A,hA,_⟩ := exists_transposed_incidence_map φ
  exact ⟨A,fun c x => (hA x (K.mkQ c)).trans (hφ c x)⟩
end BinaryAdjacencyRank
