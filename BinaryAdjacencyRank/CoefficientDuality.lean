module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.LinearAlgebra.Dual.Basis
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Binary coefficient vectors identify with row characters by the
literal coordinate dot product. -/
theorem exists_coefficient_dot_duality {J : Type*} [Fintype J] [DecidableEq J] :
    ∃ e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2),
      ∀ c x, e c x = ∑ j, c j * x j := by
  let b := Pi.basisFun (ZMod 2) J
  refine ⟨b.toDualEquiv, ?_⟩
  intro c x
  calc
    b.toDualEquiv c x = b.toDual c (∑ j, b.repr x j • b j) := by
      rw [b.sum_repr, b.toDualEquiv_apply]
    _ = ∑ j, x j * c j := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, b.toDual_apply_left, Pi.basisFun_repr, b]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- Quotient coefficient classes are exactly the dual of the row
coannihilator, including the completeness of the registered relations. -/
theorem coefficient_quotient_dual_coannihilator_equiv {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    [Module.Finite (ZMod 2) E]
    (e : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) (K : Submodule (ZMod 2) V) :
    Nonempty ((V ⧸ K) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator) := by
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
  exact ⟨(Submodule.quotEquivOfEq K R.ker hker.symm).trans (R.quotKerEquivOfSurjective hsurj)⟩
end BinaryAdjacencyRank
