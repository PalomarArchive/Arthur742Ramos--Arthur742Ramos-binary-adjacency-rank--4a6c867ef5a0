module

public import BinaryAdjacencyRank.SimultaneousIntegerRounding
public import BinaryAdjacencyRank.RoundingBudget

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The explicit universal rounding threshold bounds every coordinate
by an integer residual capacity, while preserving dense capacities. -/
theorem exists_integer_rounding_with_residual_bound (J t K : ℕ) (hJ : 0 < J)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (v : Fin J → Fin t → ℝ) (hv : ∀ j i, |v j i| ≤ 1) :
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    ∃ z : Fin J → ℤ, (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧
      ∀ i, |∑ j, ((z j : ℝ) - a j) * v j i| ≤ (H : ℝ) := by
  let τ := Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))
  obtain ⟨hτ, hbudget⟩ := rounding_union_budget J t hJ
  obtain ⟨z, hz, herr⟩ := exists_simultaneous_integer_rounding J t K hJ a ha v hv τ hτ.le hbudget
  exact ⟨z, hz, fun i => (herr i).le.trans (Nat.le_ceil τ)⟩

/-- Rounding a bounded real representation of an integer zero-sum target
leaves an integer zero-sum residual with the explicit sqrt(J log t) bound. -/
theorem exists_bounded_integer_transfer_residual (J t K : ℕ) (hJ : 0 < J)
    (v : Fin J → Fin t → ℤ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (hv : ∀ j i, |(v j i : ℝ)| ≤ 1) (u : Fin t → ℤ) (hzero : (∑ i, u i) = 0)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (hrep : ∀ i, (∑ j, a j * (v j i : ℝ)) = (u i : ℝ)) :
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    ∃ (z : Fin J → ℤ) (e : Fin t → ℤ),
      (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∑ i, e i) = 0 ∧
      (∀ i, |(e i : ℝ)| ≤ (H : ℝ)) ∧
      ∀ i, u i = (∑ j, z j * v j i) + e i := by
  obtain ⟨z, hz, herr⟩ := exists_integer_rounding_with_residual_bound J t K hJ a ha
    (fun j i => (v j i : ℝ)) hv
  let e : Fin t → ℤ := fun i => u i - ∑ j, z j * v j i
  have hezero : (∑ i, e i) = 0 := by
    dsimp [e]
    rw [Finset.sum_sub_distrib, hzero, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hbalance, mul_zero]
    simp
  have heerror (i : Fin t) :
      (e i : ℝ) = -(∑ j, ((z j : ℝ) - a j) * (v j i : ℝ)) := by
    dsimp [e]
    rw [Int.cast_sub, Int.cast_sum]
    simp_rw [Int.cast_mul, sub_mul]
    rw [Finset.sum_sub_distrib, hrep i]
    ring
  refine ⟨z, e, hz, hezero, ?_, ?_⟩
  · intro i
    rw [heerror, abs_neg]
    exact herr i
  · intro i
    dsimp [e]
    ring

/-- The remaining integer residual is represented exactly by the t-1
standard sparse transfer directions, with the same residual capacity. -/
theorem exists_dense_sparse_integer_transfers (J t K : ℕ) (hJ : 0 < J)
    (v : Fin J → Fin (t + 1) → ℤ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (hv : ∀ j i, |(v j i : ℝ)| ≤ 1) (u : Fin (t + 1) → ℤ) (hzero : (∑ i, u i) = 0)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (hrep : ∀ i, (∑ j, a j * (v j i : ℝ)) = (u i : ℝ)) :
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t + 1 : ℕ) + 4))⌉₊
    ∃ (z : Fin J → ℤ) (b : Fin t → ℤ),
      (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∀ i, |(b i : ℝ)| ≤ (H : ℝ)) ∧
      u = (∑ j, z j • v j) + ∑ i : Fin t, b i •
        (Pi.single i.castSucc (1 : ℤ) - Pi.single (Fin.last t) 1) := by
  obtain ⟨z, e, hz, hezero, hecap, hdecomp⟩ := exists_bounded_integer_transfer_residual J (t + 1) K
    hJ v hbalance hv u hzero a ha hrep
  refine ⟨z, (fun i => e i.castSucc), hz, (fun i => hecap i.castSucc), ?_⟩
  rw [← zero_sum_transfer e hezero]
  ext i
  simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hdecomp i

end BinaryAdjacencyRank
