module

public import BinaryAdjacencyRank.ConditionedRowCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Applying a linear incidence map to every row preserves the actual
sum-zero variation space. -/
theorem exists_sumZero_row_map {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (A : E →ₗ[ZMod 2] F) :
    ∃ P : sumZeroRowSpace (I := I) (E := E) →ₗ[ZMod 2] sumZeroRowSpace (I := I) (E := F),
      ∀ M i, (P M).val i = A (M.val i) := by
  let P : sumZeroRowSpace (I := I) (E := E) →ₗ[ZMod 2] sumZeroRowSpace (I := I) (E := F) :=
    { toFun := fun M => ⟨(fun i => A (M.val i)), by
        apply (mem_sumZeroRowSpace _).mpr
        rw [← map_sum, (mem_sumZeroRowSpace M.val).mp M.property, map_zero]⟩
      map_add' := by intro M N; apply Subtype.ext; funext i; exact A.map_add _ _
      map_smul' := by intro c M; apply Subtype.ext; funext i; exact A.map_smul c _ }
  exact ⟨P, fun _ _ => rfl⟩

/-- A character of the incidence-row space pulls back by applying the
incidence map's dual separately in each row. -/
theorem row_character_pullback {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (A : E →ₗ[ZMod 2] F)
    (P : sumZeroRowSpace (I := I) (E := E) →ₗ[ZMod 2] sumZeroRowSpace (I := I) (E := F))
    (hP : ∀ M i, (P M).val i = A (M.val i)) (T : I → Module.Dual (ZMod 2) F) :
    (rowTestMap T).comp P = rowTestMap (fun i => (T i).comp A) := by
  apply LinearMap.ext
  intro M
  simp only [LinearMap.comp_apply, rowTestMap_apply, hP]

/-- The physical Fourier formula remains valid after the linear map from
labels to the candidate's incidence rows. Thus equation (3.2) computes the
actual incidence-domain characters rather than only formal label tests. -/
theorem conditioned_incidence_character_quotient_abs {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] [AddCommGroup F] [Module (ZMod 2) F]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty)
    (u : (∀ i, X i) → sumZeroRowSpace (I := I) (E := E))
    (hu : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (u x).val i = f i (x i) - f i (x₀ i))
    (A : E →ₗ[ZMod 2] F)
    (P : sumZeroRowSpace (I := I) (E := E) →ₗ[ZMod 2] sumZeroRowSpace (I := I) (E := F))
    (hP : ∀ M i, (P M).val i = A (M.val i)) (T : I → Module.Dual (ZMod 2) F) :
    |binaryFourier (fun x => P (u x))
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)) (rowTestMap T)| =
      |(∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : X i, binarySign ((L + (T i).comp A) (f i x))) / Fintype.card (X i))) /
        ((Fintype.card E : ℝ) *
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
            Fintype.card (∀ i, X i))| := by
  have heq : binaryFourier (fun x => P (u x))
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)) (rowTestMap T) =
      binaryFourier u (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v))
        (rowTestMap (fun i => (T i).comp A)) := by
    have hchar := row_character_pullback A P hP T
    change (∑ x ∈ _, binarySign (((rowTestMap T).comp P) (u x))) / _ = _
    rw [hchar]
    rfl
  rw [heq]
  exact conditioned_row_character_quotient_abs f v x₀ hfeasible u hu (fun i => (T i).comp A)

end BinaryAdjacencyRank
