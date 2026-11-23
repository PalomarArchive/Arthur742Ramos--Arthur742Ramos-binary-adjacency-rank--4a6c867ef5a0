module
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The coefficient quotient duality retains the exact evaluation formula
on every original coefficient vector and every admissible row variation. -/
theorem exists_coefficient_quotient_duality_with_evaluation {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    [Module.Finite (ZMod 2) E]
    (e : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) (K : Submodule (ZMod 2) V) :
    ∃ q : (V ⧸ K) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator,
      ∀ v x, q (K.mkQ v) x = e v x.val := by
  let D := K.map e.toLinearMap
  let A := D.dualCoannihilator
  let R : V →ₗ[ZMod 2] Module.Dual (ZMod 2) A := A.dualRestrict.comp e.toLinearMap
  have hker : R.ker = K := by
    rw [LinearMap.ker_comp, Submodule.dualRestrict_ker_eq_dualAnnihilator]
    have hdouble : A.dualAnnihilator = D := Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [hdouble]
    exact Submodule.comap_map_eq_of_injective e.injective K
  have hsurj : Function.Surjective R :=
    (Subspace.dualRestrict_surjective (W := A)).comp e.surjective
  refine ⟨(Submodule.quotEquivOfEq K R.ker hker.symm).trans (R.quotKerEquivOfSurjective hsurj),?_⟩
  intro v x
  rfl
end BinaryAdjacencyRank
