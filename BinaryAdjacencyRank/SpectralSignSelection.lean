module

public import BinaryAdjacencyRank.DualityChain

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An absolute spectral set contains at least half its rows with the same
bias sign. On this subset the global absolute bias is at least the original
pointwise threshold, so the signed forward iteration applies. -/
theorem exists_large_same_sign_bias {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (ε : ℝ)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|) :
    ∃ S : Finset E, S ⊆ A ∧ S.Nonempty ∧ A.card ≤ 2 * S.card ∧
      ε * S.card * Y.card ≤ |∑ a ∈ S, ∑ y ∈ Y, binarySign (B a y)| := by
  let R := fun a => ∑ y ∈ Y, binarySign (B a y)
  let P := A.filter (fun a => 0 ≤ R a)
  let N := A.filter (fun a => ¬0 ≤ R a)
  have htotal : P.card + N.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun a => 0 ≤ R a)
  by_cases hP : A.card ≤ 2 * P.card
  · have hPnonempty : P.Nonempty := by
      apply Finset.card_pos.mp
      have := hA.card_pos
      omega
    refine ⟨P, Finset.filter_subset _ _, hPnonempty, hP, ?_⟩
    apply global_bias_of_positive_rows
    intro a ha
    obtain ⟨haA, hRa⟩ := Finset.mem_filter.mp ha
    have h := hspec a haA
    change ε * Y.card ≤ |R a| at h
    rw [abs_of_nonneg hRa] at h
    exact h
  · have hN : A.card ≤ 2 * N.card := by omega
    have hNnonempty : N.Nonempty := by
      apply Finset.card_pos.mp
      have := hA.card_pos
      omega
    refine ⟨N, Finset.filter_subset _ _, hNnonempty, hN, ?_⟩
    calc
      _ = ∑ _ ∈ N, ε * Y.card := by simp; ring
      _ ≤ ∑ a ∈ N, -R a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨haA, hRa⟩ := Finset.mem_filter.mp ha
        have h := hspec a haA
        change ε * Y.card ≤ |R a| at h
        rwa [abs_of_neg (lt_of_not_ge hRa)] at h
      _ = -(∑ a ∈ N, R a) := by rw [Finset.sum_neg_distrib]
      _ ≤ _ := neg_le_abs _

end BinaryAdjacencyRank
