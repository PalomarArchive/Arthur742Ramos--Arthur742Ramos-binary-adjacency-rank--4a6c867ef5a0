module

public import BinaryAdjacencyRank.RowTestKernel

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Membership in the row variation space is the literal sum equation. -/
theorem mem_sumZeroRowSpace {I E : Type*} [Fintype I] [AddCommGroup E] [Module (ZMod 2) E]
    (M : I → E) : M ∈ sumZeroRowSpace ↔ (∑ i, M i) = 0 := by
  simp [sumZeroRowSpace, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

/-- The row test map evaluates as the counting sum of the tests. -/
theorem rowTestMap_apply {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (T : I → Module.Dual (ZMod 2) E) (M : sumZeroRowSpace (I := I) (E := E)) :
    rowTestMap T M = ∑ i, T i (M.val i) := by
  simp [rowTestMap, LinearMap.lsum_apply, LinearMap.sum_apply]

/-- The kernel of row-test restriction is exactly the diagonal family. -/
theorem rowTestMap_ker {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] :
    LinearMap.ker (rowTestMap (I := I) (E := E)) = diagonalRowTests := by
  ext T
  change rowTestMap T = 0 ↔ ∀ i j, T i = T j
  rw [← row_test_annihilates_sum_zero_iff T]
  constructor
  · intro h M hsum
    have hM : M ∈ sumZeroRowSpace := (mem_sumZeroRowSpace M).mpr hsum
    have hh := congrArg (fun L : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) => L ⟨M, hM⟩) h
    simpa only [rowTestMap_apply, LinearMap.zero_apply] using hh
  · intro h
    apply LinearMap.ext
    intro M
    simpa only [rowTestMap_apply, LinearMap.zero_apply] using h M.val ((mem_sumZeroRowSpace M.val).mp M.property)

/-- Every character on the row variation space has a family of row tests. -/
theorem rowTestMap_surjective {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] :
    Function.Surjective (rowTestMap (I := I) (E := E)) := by
  letI : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := binaryScalarSmulCommClass
  exact (Subspace.dualRestrict_surjective (W := sumZeroRowSpace (I := I) (E := E))).comp
    (LinearMap.lsum (ZMod 2) (fun _ : I => E) (ZMod 2)).surjective

/-- The row-test character space is the quotient by common tests, exactly
as in the B^ell/diag(B) indexing in Lemma 5. -/
theorem row_character_quotient_equiv {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] :
    Nonempty (((I → Module.Dual (ZMod 2) E) ⧸ diagonalRowTests) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E))) := by
  rw [← rowTestMap_ker]
  exact ⟨(rowTestMap (I := I) (E := E)).quotKerEquivOfSurjective rowTestMap_surjective⟩

/-- The sum-zero variation space has one row's worth of linear relations. -/
theorem sumZeroRowSpace_finrank {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] :
    Module.finrank (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) =
      (Fintype.card I - 1) * Module.finrank (ZMod 2) E := by
  let f : (I → E) →ₗ[ZMod 2] E := ∑ i : I, LinearMap.proj i
  let i₀ : I := Classical.arbitrary I
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨Pi.single i₀ x, ?_⟩
    simp [f, LinearMap.sum_apply, LinearMap.proj_apply, Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos
  have hc := congrArg (fun n : ℕ => n * Module.finrank (ZMod 2) E) (Nat.sub_add_cancel hcard)
  simp only [Nat.add_mul, one_mul] at hc
  change Module.finrank (ZMod 2) f.ker = _
  omega

/-- The character quotient has |E|^(ell-1) elements in the finite binary
case, including the one-row endpoint. -/
theorem row_character_quotient_card {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] :
    Nat.card ((I → Module.Dual (ZMod 2) E) ⧸ diagonalRowTests) =
      (Nat.card E) ^ (Fintype.card I - 1) := by
  obtain ⟨e⟩ := row_character_quotient_equiv (I := I) (E := E)
  rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Subspace.dual_finrank_eq, sumZeroRowSpace_finrank,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)]
  rw [Nat.mul_comm (Fintype.card I - 1) (Module.finrank (ZMod 2) E), pow_mul]

end BinaryAdjacencyRank
