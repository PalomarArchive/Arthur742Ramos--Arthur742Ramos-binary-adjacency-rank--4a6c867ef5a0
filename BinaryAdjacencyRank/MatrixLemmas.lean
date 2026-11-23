module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical
namespace BinaryAdjacencyRank

/-- Subadditivity of binary matrix rank, proved through the ranges of linear maps. -/
theorem binary_matrix_rank_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ (ZMod 2)) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Adding the all-ones binary matrix increases rank by at most one. -/
theorem binary_matrix_rank_add_ones_le {ι : Type*} [Fintype ι]
    (A : Matrix ι ι (ZMod 2)) :
    (A + Matrix.of (fun _ _ => (1 : ZMod 2))).rank ≤ A.rank + 1 := by
  have hr : (Matrix.of (fun _ _ : ι => (1 : ZMod 2))).rank ≤ 1 := by
    convert Matrix.rank_vecMulVec_le (fun _ : ι => (1 : ZMod 2))
      (fun _ : ι => (1 : ZMod 2)) using 1 <;> simp [Matrix.vecMulVec]
  exact (binary_matrix_rank_add_le _ _).trans (Nat.add_le_add_left hr _)

/-- If a model agrees off the diagonal and its diagonal vanishes on a set,
its principal submatrix is exactly the induced adjacency matrix. -/
theorem rankOn_le_model_rank_of_diag_zero {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) (s : Finset (Fin N))
    (hoff : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → A x y = G.adjMatrix (ZMod 2) x y)
    (hdiag : ∀ x ∈ s, A x x = 0) : binaryRankOn G s ≤ A.rank := by
  have heq : A.submatrix (fun x : {v // v ∈ s} => x.val) (fun x : {v // v ∈ s} => x.val) =
      (G.adjMatrix (ZMod 2)).submatrix
        (fun x : {v // v ∈ s} => x.val) (fun x : {v // v ∈ s} => x.val) := by
    ext x y
    by_cases h : x.val = y.val
    · simp [Matrix.submatrix_apply, h, hdiag y.val y.prop]
    · exact hoff x.val x.prop y.val y.prop h
  unfold binaryRankOn
  rw [← heq]
  exact A.rank_submatrix_le _ _

/-- On a set with constant model diagonal one, complementing the graph is a
rank-one update of the model's principal submatrix. -/
theorem rankOn_compl_le_model_rank_add_one_of_diag_one {N : ℕ}
    (G : SimpleGraph (Fin N)) (A : Matrix (Fin N) (Fin N) (ZMod 2))
    (s : Finset (Fin N))
    (hoff : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → A x y = G.adjMatrix (ZMod 2) x y)
    (hdiag : ∀ x ∈ s, A x x = 1) : binaryRankOn Gᶜ s ≤ A.rank + 1 := by
  letI : DecidableRel Gᶜ.Adj := fun _ _ => Classical.propDecidable _
  let A' := A.submatrix (fun x : {v // v ∈ s} => x.val) (fun x : {v // v ∈ s} => x.val)
  have heq : (Gᶜ.adjMatrix (ZMod 2)).submatrix
      (fun x : {v // v ∈ s} => x.val) (fun x : {v // v ∈ s} => x.val) =
      A' + Matrix.of (fun _ _ => (1 : ZMod 2)) := by
    ext x y
    by_cases h : x.val = y.val
    · norm_num [A', Matrix.submatrix_apply, Matrix.add_apply, h, hdiag y.val y.prop] <;> decide
    · have hA := hoff x.val x.prop y.val y.prop h
      by_cases hadj : G.Adj x.val y.val
      · simp [A', Matrix.submatrix_apply, Matrix.add_apply,
          SimpleGraph.adjMatrix, SimpleGraph.compl_adj, h, hadj] at hA ⊢
        norm_num [hA] <;> decide
      · simp [A', Matrix.submatrix_apply, Matrix.add_apply,
          SimpleGraph.adjMatrix, SimpleGraph.compl_adj, h, hadj] at hA ⊢
        norm_num [hA] <;> decide
  unfold binaryRankOn
  rw [heq]
  exact (binary_matrix_rank_add_ones_le A').trans
    (Nat.add_le_add_right (A.rank_submatrix_le _ _) 1)

end BinaryAdjacencyRank
