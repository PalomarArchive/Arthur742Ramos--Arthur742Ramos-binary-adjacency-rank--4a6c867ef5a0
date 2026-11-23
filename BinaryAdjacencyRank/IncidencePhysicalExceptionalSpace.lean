module
public import BinaryAdjacencyRank.IncidenceExceptionalDuality
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The literal physical incidence pairing identifies its intrinsic
exceptional character dimension with the protected quotient-span dimension.
This applies equally to one candidate and to the paired coefficient space. -/
theorem incidence_physical_exceptional_dimension {C Q V R : Type*}
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup R] [Module (ZMod 2) R]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [DecidableEq (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (π : C →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (L : C →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (A : D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ c x, e (π c) (A x) = L c x.val)
    (S : Finset (Module.Dual (ZMod 2) V)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {ψ : Module.Dual (ZMod 2) R | ψ.comp A ∈
        S.image D.dualCoannihilator.dualRestrict+S.image D.dualCoannihilator.dualRestrict}) =
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (π '' {c : C | L c ∈ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S})) := by
  classical
  let φ : Q →ₗ[ZMod 2] Module.Dual (ZMod 2) D.dualCoannihilator := A.dualMap.comp e.toLinearMap
  have hφ (c : C) : φ (π c) = D.dualCoannihilator.dualRestrict (L c) := by
    apply LinearMap.ext
    intro x
    exact hpairing c x
  have hA (q : Q) : (e q).comp A = φ q := rfl
  have hh := incidence_character_exceptional_dimension e A φ hA
    ((S.image D.dualCoannihilator.dualRestrict : Finset (Module.Dual (ZMod 2) D.dualCoannihilator)) : Set _)
  have heq := finite_registered_exceptional_dimension_identity π hπ L
    D.dualCoannihilator.dualRestrict D (protected_restriction_kernel D) φ hφ S
  calc
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {q : Q | φ q ∈ S.image D.dualCoannihilator.dualRestrict+S.image D.dualCoannihilator.dualRestrict}) := by
      let S' := S.image D.dualCoannihilator.dualRestrict
      change Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {ψ : Module.Dual (ZMod 2) R | ψ.comp A ∈ ((S'+S' : Finset _) : Set _)}) =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            {q : Q | φ q ∈ ((S'+S' : Finset _) : Set _)})
      have hcoe := Finset.coe_add S' S'
      rw [hcoe]
      exact hh
    _ = _ := heq
end BinaryAdjacencyRank
