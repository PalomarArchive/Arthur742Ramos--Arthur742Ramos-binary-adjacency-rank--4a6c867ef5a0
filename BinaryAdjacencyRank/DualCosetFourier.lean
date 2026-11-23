module
public import BinaryAdjacencyRank.CountingFourier
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- Orthogonality of a finite dual subspace is the literal coannihilator
membership test, including proper affine row spaces. -/
theorem binary_dual_subspace_orthogonality {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C] (x : V) :
    (∑ L : C, binarySign (L.val x)) =
      if x ∈ C.dualCoannihilator then (Fintype.card C : ℝ) else 0 := by
  classical
  let T : C →ₗ[ZMod 2] ZMod 2 := (Module.Dual.eval (ZMod 2) V x).comp C.subtype
  have hz : T = 0 ↔ x ∈ C.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h L hL
      have hh := congrArg (fun F : C →ₗ[ZMod 2] ZMod 2 => F ⟨L,hL⟩) h
      exact hh
    · intro h
      exact LinearMap.ext (fun L => h L.val L.property)
  have hh := sum_binarySign_linear (E := C) T
  simpa only [T, LinearMap.comp_apply, Module.Dual.eval_apply, Submodule.subtype_apply, hz] using hh

/-- Exact weighted Fourier expansion on an affine coset of the code
annihilator, including a further character in the numerator. -/
theorem affine_dual_coset_character_expansion {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (u : V) (η : Module.Dual (ZMod 2) V) :
    (Fintype.card C : ℝ) *
      (∑ x : V, if x - u ∈ C.dualCoannihilator then μ x * binarySign (η x) else 0) =
      ∑ L : C, binarySign (L.val u) * (∑ x : V, μ x * binarySign ((η + L.val) x)) := by
  classical
  have he (L : C) (x : V) :
      binarySign (η x) * binarySign (L.val (x - u)) =
      binarySign (L.val u) * binarySign ((η + L.val) x) := by
    simp only [ZModModule.sub_eq_add, map_add, LinearMap.add_apply, binarySign_add]
    ring
  calc
    _ = ∑ x : V, μ x * binarySign (η x) *
        (if x - u ∈ C.dualCoannihilator then (Fintype.card C : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    _ = ∑ x : V, μ x * binarySign (η x) * ∑ L : C, binarySign (L.val (x - u)) := by
      simp only [binary_dual_subspace_orthogonality]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc, he]
      ring
end BinaryAdjacencyRank
