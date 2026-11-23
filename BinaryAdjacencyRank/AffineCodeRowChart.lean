module
public import BinaryAdjacencyRank.AffineRowDomainChart
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal registered-code matrix fibre is the nominal sum-zero
row domain, with its exact coordinate subtraction formula. -/
theorem exists_affine_code_row_chart {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2))
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ a x, e a x = ∑ l, a l*x l) (ref : I → C → ZMod 2) :
    ∃ chart : {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} ≃
        sumZeroRowSpace (I := I) (E := (K.map e.toLinearMap).dualCoannihilator),
      ∀ M i l, ((chart M).val i).val l = M.val i l-ref i l := by
  let D := K.map e.toLinearMap
  have hiff (M : I → C → ZMod 2) :
      (∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l) ↔
        ∀ i φ, φ ∈ D → φ (M i) = φ (ref i) := by
    constructor
    · intro h i φ hφ
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hφ
      change e a (M i) = e a (ref i)
      rw [he,he]
      exact h i a ha
    · intro h i a ha
      have hh := h i (e a) (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
      rwa [he,he] at hh
  let E : {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} ≃
      {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
        ∀ i φ, φ ∈ D → φ (M i) = φ (ref i)} :=
    { toFun := fun M => ⟨M.val,M.property.1,(hiff M.val).mp M.property.2⟩
      invFun := fun M => ⟨M.val,M.property.1,(hiff M.val).mpr M.property.2⟩
      left_inv := by intro M; rfl
      right_inv := by intro M; rfl }
  obtain ⟨chart,hrow⟩ := exists_affine_row_domain_equiv_with_rows D ref (∑ i, ref i) rfl
  refine ⟨E.trans chart,?_⟩
  intro M i l
  change ((chart (E M)).val i).val l = M.val i l-ref i l
  have hh := congrFun (hrow (E M) i) l
  change ((chart (E M)).val i).val l = M.val i l-ref i l at hh
  exact hh

/-- The genuine affine code-constrained matrix fibre has the exact source
cardinality, including all registered row and fixed column relations. -/
theorem affine_code_row_domain_card {I C : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2))
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ a x, e a x = ∑ l, a l*x l) (ref : I → C → ZMod 2) :
    Nat.card {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} =
      2^((Fintype.card I-1)*(Fintype.card C-Module.finrank (ZMod 2) K)) := by
  classical
  obtain ⟨chart,_⟩ := exists_affine_code_row_chart K e he ref
  letI : Fintype (sumZeroRowSpace (I := I) (E := (K.map e.toLinearMap).dualCoannihilator)) := Fintype.ofFinite _
  rw [Nat.card_congr chart,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card,sumZeroRowSpace_finrank]
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (K.map e.toLinearMap)
  rw [e.finrank_map_eq] at hd
  have hdim : Module.finrank (ZMod 2) (C → ZMod 2) = Fintype.card C := by simp
  rw [hdim] at hd
  have hrest : Module.finrank (ZMod 2) (K.map e.toLinearMap).dualCoannihilator =
      Fintype.card C-Module.finrank (ZMod 2) K := by omega
  rw [hrest]
end BinaryAdjacencyRank
