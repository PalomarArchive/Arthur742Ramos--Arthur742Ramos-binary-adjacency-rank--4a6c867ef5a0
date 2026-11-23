module
public import BinaryAdjacencyRank.RowCharacterQuotient
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Once coefficient classes are identified with row characters, the
only additional relations between row tests are the common tests fixed
by the prescribed column sums. -/
theorem quotient_row_character_equiv {I B E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    (e : B ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) :
    Nonempty (((I → B) ⧸ LinearMap.range
      (LinearMap.pi (fun _ : I => (LinearMap.id : B →ₗ[ZMod 2] B)))) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E))) := by
  classical
  let F : (I → B) →ₗ[ZMod 2] (I → Module.Dual (ZMod 2) E) := {
    toFun := fun T i => e (T i)
    map_add' := by intro T U; funext i; exact e.map_add _ _
    map_smul' := by intro c T; funext i; exact e.map_smul c (T i) }
  let C : B →ₗ[ZMod 2] (I → B) := LinearMap.pi (fun _ : I => LinearMap.id)
  let R := (rowTestMap (I := I) (E := E)).comp F
  have hker : R.ker = C.range := by
    ext T
    constructor
    · intro h
      have hh : F T ∈ diagonalRowTests := by
        rw [← rowTestMap_ker]
        exact h
      change ∀ i j, e (T i) = e (T j) at hh
      let i₀ : I := Classical.choice inferInstance
      refine ⟨T i₀, ?_⟩
      funext i
      exact (e.injective (hh i i₀)).symm
    · rintro ⟨b, rfl⟩
      change rowTestMap (F (C b)) = 0
      rw [← LinearMap.mem_ker, rowTestMap_ker]
      change ∀ i j, e b = e b
      exact fun _ _ => rfl
  have hsurj : Function.Surjective R := by
    intro φ
    obtain ⟨T, hT⟩ := rowTestMap_surjective (I := I) (E := E) φ
    refine ⟨fun i => e.symm (T i), ?_⟩
    change rowTestMap (F (fun i => e.symm (T i))) = φ
    have heq : F (fun i => e.symm (T i)) = T := by
      funext i
      exact e.apply_symm_apply (T i)
    rw [heq, hT]
  exact ⟨(Submodule.quotEquivOfEq C.range R.ker hker.symm).trans
    (R.quotKerEquivOfSurjective hsurj)⟩
end BinaryAdjacencyRank
