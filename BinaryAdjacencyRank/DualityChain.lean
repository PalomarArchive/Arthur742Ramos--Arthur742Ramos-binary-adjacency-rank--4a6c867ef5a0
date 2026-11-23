module

public import BinaryAdjacencyRank.SpectralStep
public import BinaryAdjacencyRank.DualityGrowth

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A lower bound on every row bias gives the corresponding global absolute
bias. This is used only after the squaring step has made the biases positive. -/
theorem global_bias_of_positive_rows {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (ε : ℝ) (h : ∀ a ∈ A, ε * Y.card ≤ ∑ y ∈ Y, binarySign (B a y)) :
    ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)| := by
  calc
    _ = ∑ _ ∈ A, ε * Y.card := by simp; ring
    _ ≤ ∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y) := Finset.sum_le_sum h
    _ ≤ _ := le_abs_self _

/-- Actual dyadic spectral iterates, rather than a hypothetical sequence of
cardinalities. Every forward step records its multiplicities and retained
ordered-pair density; the bias threshold is the explicit squaring formula. -/
theorem exists_biased_dyadic_chain {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε : 0 < ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ∃ (X : ℕ → Finset E) (j : ℕ → ℕ), X 0 = A ∧
      (∀ i, (X i).Nonempty) ∧
      (∀ i, dualityBiasThreshold ε i * (X i).card * Y.card ≤
        |∑ a ∈ X i, ∑ y ∈ Y, binarySign (B a y)|) ∧
      (∀ i, j i ≤ n ∧
        X (i + 1) ⊆ ((X i) ×ˢ (X i)).image (fun p => p.1 + p.2) ∧
        (∀ s ∈ X (i + 1), 2 ^ (j i) ≤ sumRepresentationCount (X i) s ∧
          sumRepresentationCount (X i) s < 2 ^ (j i + 1)) ∧
        (∀ s ∈ X (i + 1), dualityBiasThreshold ε (i + 1) * Y.card ≤
          ∑ y ∈ Y, binarySign (B s y)) ∧
        dualityBiasThreshold ε (i + 1) * ((X i).card : ℝ) ^ 2 ≤
          (n + 1 : ℝ) * (((X i) ×ˢ (X i)).filter
            (fun p => p.1 + p.2 ∈ X (i + 1))).card) := by
  let State := fun i : ℕ => {T : Finset E // T.Nonempty ∧
    dualityBiasThreshold ε i * T.card * Y.card ≤
      |∑ a ∈ T, ∑ y ∈ Y, binarySign (B a y)|}
  have hstep (i : ℕ) (s : State i) :
      ∃ (s' : State (i + 1)) (j : ℕ), j ≤ n ∧
        s'.val ⊆ (s.val ×ˢ s.val).image (fun p => p.1 + p.2) ∧
        (∀ v ∈ s'.val, 2 ^ j ≤ sumRepresentationCount s.val v ∧
          sumRepresentationCount s.val v < 2 ^ (j + 1)) ∧
        (∀ v ∈ s'.val, dualityBiasThreshold ε (i + 1) * Y.card ≤
          ∑ y ∈ Y, binarySign (B v y)) ∧
        dualityBiasThreshold ε (i + 1) * (s.val.card : ℝ) ^ 2 ≤
          (n + 1 : ℝ) * ((s.val ×ˢ s.val).filter
            (fun p => p.1 + p.2 ∈ s'.val)).card := by
    obtain ⟨j, T, hj, hsub, hT, hrep, hspec, hpairs⟩ :=
      exists_biased_dyadic_step B s.val Y s.property.1 hY n
        (s.val.card_le_univ.trans hambient) (dualityBiasThreshold ε i)
        (dualityBiasThreshold_pos ε hε i) s.property.2
    rw [← dualityBiasThreshold_succ] at hspec hpairs
    exact ⟨⟨T, hT, global_bias_of_positive_rows B T Y _ hspec⟩,
      j, hj, hsub, hrep, hspec, hpairs⟩
  choose next bin hnext using hstep
  let initial : State 0 := ⟨A, hA, by simpa only [dualityBiasThreshold_zero] using hbias⟩
  let seq : (i : ℕ) → State i := fun i => Nat.recOn i initial (fun k s => next k s)
  have hseq (i : ℕ) : seq (i + 1) = next i (seq i) := rfl
  refine ⟨fun i => (seq i).val, fun i => bin i (seq i), rfl,
    fun i => (seq i).property.1, fun i => (seq i).property.2, ?_⟩
  intro i
  simpa only [hseq] using hnext i (seq i)

/-- The constructed spectral chain has a stopping stage before any power of
the requested growth factor that exceeds the ambient cardinality. -/
theorem biased_dyadic_chain_has_growth_stop {E : Type*} [Fintype E]
    (X : ℕ → Finset E) (hX : (X 0).Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ i < t, ((X (i + 1)).card : ℝ) ≤ K * (X i).card := by
  exact exists_cardinality_growth_stop (fun i => (X i).card) K hK
    (Fintype.card E) t hX.card_pos (X t).card_le_univ hpower

end BinaryAdjacencyRank
