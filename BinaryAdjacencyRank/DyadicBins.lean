module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.FiniteCover
public import Mathlib.Data.Nat.Log

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Dyadic bins select a large fraction of physical positions without
identifying positions with the same weight. The extra endpoint bin handles
weights equal to 2^n, including the zero-dimensional case n = 0. -/
theorem exists_large_dyadic_cell {V : Type*} (P : Finset V) (hP : P.Nonempty)
    (r : V → ℕ) (n : ℕ) (hpos : ∀ v ∈ P, r v ≠ 0)
    (hbound : ∀ v ∈ P, r v ≤ 2 ^ n) :
    ∃ j : ℕ, j ≤ n ∧ P.card ≤ (n + 1) *
      (P.filter (fun v => 2 ^ j ≤ r v ∧ r v < 2 ^ (j + 1))).card := by
  let C := Finset.range (n + 1)
  let B := fun j => P.filter (fun v => 2 ^ j ≤ r v ∧ r v < 2 ^ (j + 1))
  have hcover : P ⊆ C.biUnion B := by
    intro v hv
    let j := Nat.log 2 (r v)
    have hj : j < n + 1 := by
      apply Nat.log_lt_of_lt_pow (hpos v hv)
      exact (hbound v hv).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    exact Finset.mem_filter.mpr ⟨hv, Nat.pow_log_le_self 2 (hpos v hv),
      Nat.lt_pow_succ_log_self (by decide) (r v)⟩
  obtain ⟨j, hj, hcell⟩ := exists_large_cover_cell P hP C B hcover
  refine ⟨j, by have := Finset.mem_range.mp hj; omega, ?_⟩
  simpa only [C, B, Finset.card_range] using hcell

/-- For each first coordinate there is at most one second coordinate in a
representation of a fixed sum. -/
theorem sumRepresentationCount_le_card {E : Type*} [AddCommGroup E]
    (A : Finset E) (s : E) : sumRepresentationCount A s ≤ A.card := by
  apply Finset.card_le_card_of_injOn (fun xy : E × E => xy.1)
  · intro xy hxy
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
  · intro xy hxy zw hzw hfirst
    change xy.1 = zw.1 at hfirst
    have hxySum := (Finset.mem_filter.mp hxy).2
    have hzwSum := (Finset.mem_filter.mp hzw).2
    apply Prod.ext hfirst
    apply add_left_cancel (a := xy.1)
    calc
      xy.1 + xy.2 = s := hxySum
      _ = zw.1 + zw.2 := hzwSum.symm
      _ = xy.1 + zw.2 := by rw [hfirst]

/-- Every actual pair gives a positive representation count for its sum. -/
theorem sumRepresentationCount_pos_of_pair {E : Type*} [AddCommGroup E]
    (A : Finset E) (x y : E) (hx : x ∈ A) (hy : y ∈ A) :
    0 < sumRepresentationCount A (x + y) := by
  apply Finset.card_pos.mpr
  exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩

/-- Summing representation counts over a set equals the number of physical
ordered pairs whose sum lies in that set. -/
theorem sum_sumRepresentationCount {E : Type*} [AddCommGroup E]
    (A S : Finset E) :
    ∑ s ∈ S, sumRepresentationCount A s =
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) S (fun xy => xy.1 + xy.2)

/-- The representation-count bin used in the approximate-duality iteration.
It keeps at least a 1/(n+1) fraction of the good ordered pairs, and every
selected sum has between 2^j and 2^(j+1) representations. -/
theorem exists_sum_representation_bin {E : Type*} [AddCommGroup E]
    (A S : Finset E) (n : ℕ) (hcard : A.card ≤ 2 ^ n)
    (hpairs : ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).Nonempty) :
    ∃ (j : ℕ) (T : Finset E), j ≤ n ∧ T ⊆ S ∧ T.Nonempty ∧
      (∀ s ∈ T, 2 ^ j ≤ sumRepresentationCount A s ∧
        sumRepresentationCount A s < 2 ^ (j + 1)) ∧
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤
        (n + 1) * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card ∧
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card ≤ 2 ^ (j + 1) * T.card := by
  let P := (A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)
  have hpos (xy : E × E) (hxy : xy ∈ P) : sumRepresentationCount A (xy.1 + xy.2) ≠ 0 := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
    exact (sumRepresentationCount_pos_of_pair A _ _ hx hy).ne'
  have hbound (xy : E × E) (_ : xy ∈ P) : sumRepresentationCount A (xy.1 + xy.2) ≤ 2 ^ n :=
    (sumRepresentationCount_le_card A _).trans hcard
  obtain ⟨j, hj, hbin⟩ := exists_large_dyadic_cell P hpairs
    (fun xy => sumRepresentationCount A (xy.1 + xy.2)) n hpos hbound
  let T := S.filter (fun s => 2 ^ j ≤ sumRepresentationCount A s ∧
    sumRepresentationCount A s < 2 ^ (j + 1))
  have heq : P.filter (fun xy => 2 ^ j ≤ sumRepresentationCount A (xy.1 + xy.2) ∧
      sumRepresentationCount A (xy.1 + xy.2) < 2 ^ (j + 1)) =
      (A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T) := by
    ext xy
    simp only [P, T, Finset.mem_filter, and_assoc]
  rw [heq] at hbin
  have hT : T.Nonempty := by
    by_contra h
    have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hp : 0 < P.card := hpairs.card_pos
    simp only [hzero, Finset.notMem_empty, Finset.filter_false, Finset.card_empty, mul_zero] at hbin
    omega
  refine ⟨j, T, hj, Finset.filter_subset _ _, hT, ?_, hbin, ?_⟩
  · intro s hs
    exact (Finset.mem_filter.mp hs).2
  · rw [← sum_sumRepresentationCount]
    calc
      _ ≤ ∑ _ ∈ T, 2 ^ (j + 1) := Finset.sum_le_sum (fun s hs =>
        (Finset.mem_filter.mp hs).2.2.le)
      _ = _ := by simp [mul_comm]

/-- A lower bound on every selected representation count gives the matching
lower bound on the total number of ordered pairs. -/
theorem sum_pairs_card_lower_of_representations {E : Type*} [AddCommGroup E]
    (A T : Finset E) (L : ℕ) (hL : ∀ s ∈ T, L ≤ sumRepresentationCount A s) :
    L * T.card ≤ ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card := by
  rw [← sum_sumRepresentationCount]
  calc
    _ = ∑ _ ∈ T, L := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hL

end BinaryAdjacencyRank
