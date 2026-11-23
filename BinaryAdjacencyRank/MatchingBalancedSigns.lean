module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every matching permutation and orientation gives an actual balanced
sign vector. Its real inner products are exactly the signed differences
used in the moment, tail and small-ball calculations. -/
theorem exists_oriented_matching_balanced_signs (n : ℕ)
    (σ : Equiv.Perm (Fin n × ZMod 2)) (ε : Fin n → ZMod 2) :
    ∃ v : Fin n × ZMod 2 → ℝ,
      (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) = 0 ∧
      ∀ y : Fin n × ZMod 2 → ℝ,
        (∑ i, v i * y i) =
          ∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i) := by
  let v : Fin n × ZMod 2 → ℝ := fun i =>
    if (σ.symm i).2 = 0 then binarySign (ε (σ.symm i).1) else -binarySign (ε (σ.symm i).1)
  have hvalue (i : Fin n) (b : ZMod 2) : v (σ (i, b)) =
      if b = 0 then binarySign (ε i) else -binarySign (ε i) := by
    simp only [v, Equiv.symm_apply_apply]
  have htwo (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    simp
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    dsimp [v, binarySign]
    split_ifs <;> norm_num
  · rw [← Equiv.sum_comp σ v, Fintype.sum_prod_type]
    simp_rw [hvalue, htwo]
    norm_num
  · intro y
    rw [← Equiv.sum_comp σ (fun i => v i * y i), Fintype.sum_prod_type]
    simp_rw [hvalue, htwo]
    apply Finset.sum_congr rfl
    intro i hi
    norm_num
    ring

end BinaryAdjacencyRank
