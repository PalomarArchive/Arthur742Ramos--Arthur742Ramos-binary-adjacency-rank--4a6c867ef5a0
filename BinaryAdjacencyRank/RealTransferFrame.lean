module

public import BinaryAdjacencyRank.BalancedFamilyPadding
public import BinaryAdjacencyRank.BalancedRealTransfers
public import BinaryAdjacencyRank.TransferCapacity

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- One balanced frame, chosen before the capacity and target, represents
every bounded zero-sum real target. The dense total-capacity bound is
explicit and has the M sqrt(t) scale used by the reserve construction. -/
theorem exists_uniform_real_transfer_frame :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          (J : ℝ) * (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) ≤
            (C / c) * M * Real.sqrt (t : ℝ) + C * t ∧
          ∀ u : Fin t → ℝ, (∑ i, u i) = 0 → (∀ i, |u i| ≤ M) →
            ∃ a : Fin J → ℝ,
              (∀ j, |a j| ≤ (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ)) ∧
              ∀ i, (∑ j, a j * v j i) = u i := by
  obtain ⟨C, c, hC, hc, hfamily⟩ := exists_balanced_sign_family_with_size_bounds
  refine ⟨C, c, hC, hc, ?_⟩
  intro t ht htpos
  obtain ⟨J, v, hJlarge, hJsize, hsign, hbalance, hframe⟩ := hfamily t ht htpos
  refine ⟨J, v, hJlarge, hJsize, hsign, hbalance, ?_⟩
  intro M hM
  refine ⟨balanced_transfer_total_capacity t J htpos C c M hC.le hc hM hJsize, ?_⟩
  intro u hu hbound
  have hcap := (balanced_transfer_capacity t J htpos hJlarge c M hc hM).1
  exact exists_real_balanced_transfer_coefficients t J v hbalance c
    (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) M (by positivity) hM hframe hcap u hu hbound

end BinaryAdjacencyRank
