module

public import BinaryAdjacencyRank.FiniteCover
public import PFR.Main

public section
open scoped Classical Pointwise BigOperators
namespace BinaryAdjacencyRank

/-! # PFR input to the approximate-duality argument
The polynomial Freiman–Ruzsa theorem is imported from the credited upstream
PFR project, pinned to ddd44f6ce82ef48624e468662e0fbeb5e37e4026.
This module derives the large small-span subset used in §2.1. It does not
supply the approximate-duality iteration or weighted flattening argument.
-/

/-- Small doubling in a finite binary vector space yields a large subset
whose linear span has polynomial relative size. The constants 2 and 4 agree
with the coset-intersection argument following [8, Theorem 1.2] in §2.1. -/
theorem pfr_small_span_subset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (A : Finset E) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hdouble : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ A' : Finset E, A' ⊆ A ∧
      (A.card : ℝ) / (2 * K ^ (12 : ℕ)) ≤ (A'.card : ℝ) ∧
      (Nat.card (Submodule.span (ZMod 2) (A' : Set E)) : ℝ) ≤
        4 * K ^ (12 : ℕ) * A'.card := by
  have hAdouble : (((A : Set E) + (A : Set E)).ncard : ℝ) ≤ K * (A : Set E).ncard := by
    simpa only [← Finset.coe_add, Set.ncard_coe_finset] using hdouble
  obtain ⟨H, c, hc, hH, hcov⟩ := PFR_conjecture (by simpa using hA) hAdouble
  let C : Finset E := c.toFinite.toFinset
  let B : E → Finset E := fun v => A.filter (fun x => x - v ∈ H)
  have hcover : A ⊆ C.biUnion B := by
    intro x hx
    obtain ⟨v, hv, h, hh, heq⟩ := hcov hx
    refine Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩
    · exact (Set.Finite.mem_toFinset _).mpr hv
    · apply Finset.mem_filter.mpr
      refine ⟨hx, ?_⟩
      rw [← heq]
      simpa using hh
  obtain ⟨v, _, hcell⟩ := exists_large_cover_cell A hA C B hcover
  have hC : (C.card : ℝ) < 2 * K ^ (12 : ℕ) := by
    simpa [C, Real.rpow_natCast] using hc
  have hHcard : Nat.card H ≤ A.card := by
    change Nat.card H ≤ (A : Set E).ncard at hH
    simpa only [Set.ncard_coe_finset] using hH
  have hreal : (A.card : ℝ) ≤ (B v).card * (2 * K ^ (12 : ℕ)) := by
    have h₁ : (A.card : ℝ) ≤ C.card * (B v).card := by exact_mod_cast hcell
    have h₂ : (0 : ℝ) ≤ (B v).card := Nat.cast_nonneg _
    nlinarith
  have hden : 0 < 2 * K ^ (12 : ℕ) := by positivity
  have hlarge : (A.card : ℝ) / (2 * K ^ (12 : ℕ)) ≤ (B v).card :=
    (div_le_iff₀ hden).mpr hreal
  refine ⟨B v, Finset.filter_subset _ _, hlarge, ?_⟩
  have hspan := span_card_le_twice_subspace_of_coset H v (B v)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have hspanR : (Nat.card (Submodule.span (ZMod 2) (B v : Set E)) : ℝ) ≤
      2 * Nat.card H := by exact_mod_cast hspan
  have hHR : (Nat.card H : ℝ) ≤ A.card := by exact_mod_cast hHcard
  nlinarith

end BinaryAdjacencyRank
