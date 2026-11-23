module
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Literal candidate form evaluations belong to the actual registered
row coannihilator. Every column coordinate is retained in the linear map. -/
theorem exists_protected_incidence_row_map {J V : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V)
    (hK : ∀ a ∈ K, (∑ j, a j • L j) ∈ D) :
    ∃ A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator,
      ∀ x j, (A x).val j = L j x.val := by
  have hmem (x : D.dualCoannihilator) :
      (fun j => L j x.val) ∈ (K.map e.toLinearMap).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hφ
    change e a (fun j => L j x.val) = 0
    rw [he]
    have hh := (Submodule.mem_dualCoannihilator x.val).mp x.property (∑ j, a j • L j) (hK a ha)
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hh
  let A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator :=
    { toFun := fun x => ⟨(fun j => L j x.val),hmem x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext j
        exact (L j).map_add x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext j
        exact (L j).map_smul c x.val }
  exact ⟨A,fun _ _ => rfl⟩

/-- The physical column-evaluation map and coefficient quotient duality
have precisely the pairing required by the finite replacement theorem. -/
theorem protected_incidence_coefficient_pairing {J V : Type*} [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V)
    (F : (J → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ a, F a = ∑ j, a j • L j)
    (A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator)
    (hA : ∀ x j, (A x).val j = L j x.val)
    (q : ((J → ZMod 2) ⧸ K) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator)
    (hq : ∀ a x, q (K.mkQ a) x = e a x.val) :
    ∀ a x, q (K.mkQ a) (A x) = F a x.val := by
  intro a x
  rw [hq,he,hF]
  simp only [hA,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
end BinaryAdjacencyRank
