module
public import BinaryAdjacencyRank.BinaryRepresentation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Independent rows have a square set of pivot columns, with an actual
coefficient left inverse for the joint physical-atom probability argument. -/
theorem exists_binary_pivot_columns (s m : ℕ) (M : Matrix (Fin s) (Fin m) (ZMod 2))
    (hrows : LinearIndependent (ZMod 2) M.row) :
    ∃ (ι : Fin s → Fin m) (N : Fin s → Fin s → ZMod 2),
      Function.Injective ι ∧
      ∀ i j, (∑ k : Fin s, N i k * M k (ι j)) = if i = j then 1 else 0 := by
  classical
  have hfull : Submodule.span (ZMod 2) (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← M.rank_eq_finrank_span_cols, hrows.rank_matrix]
    simp
  obtain ⟨T, b, hb⟩ : ∃ (T : Type) (b : Module.Basis T (ZMod 2) (Fin s → ZMod 2)),
      Set.range b ⊆ Set.range M.col :=
    ⟨_, Module.Basis.ofSpan hfull.ge, Module.Basis.ofSpan_subset hfull.ge⟩
  letI : Fintype T := FiniteDimensional.fintypeBasisIndex b
  have hT : Fintype.card T = s := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e : Fin s ≃ T := Fintype.equivOfCardEq (by simpa using hT.symm)
  have hex (j : Fin s) : ∃ k : Fin m, M.col k = b (e j) := hb ⟨e j, rfl⟩
  choose ι hι using hex
  have hinj : Function.Injective ι := by
    intro i j hij
    apply e.injective
    apply b.injective
    rw [← hι i, ← hι j, hij]
  let N : Fin s → Fin s → ZMod 2 := fun i k => b.repr (Pi.single k 1) (e i)
  refine ⟨ι, N, hinj, ?_⟩
  intro i j
  have hvec : M.col (ι j) = ∑ k : Fin s, M k (ι j) • (Pi.single k (1 : ZMod 2) : Fin s → ZMod 2) := by
    ext l
    simp [Matrix.col, Pi.single_apply]
  have heq := congrArg (fun v : Fin s → ZMod 2 => b.repr v (e i)) hvec
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at heq
  rw [hι j, b.repr_self, Finsupp.single_apply] at heq
  have he : e j = e i ↔ i = j := by simp [eq_comm]
  simp only [he] at heq
  calc
    (∑ k : Fin s, N i k * M k (ι j)) = ∑ k : Fin s, M k (ι j) * b.repr (Pi.single k 1) (e i) := by
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = _ := heq.symm
end BinaryAdjacencyRank
