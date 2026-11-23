module

public import BinaryAdjacencyRank.DualityPullback
public import BinaryAdjacencyRank.DualityChain

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Roll a constant rectangle back through any finite chain of dense dyadic
sum steps. Row losses multiply and each stage loses at most half the columns.
The product is explicit; no asymptotic constant hides an iteration loss. -/
theorem duality_rollback {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (X : ℕ → Finset E) (j : ℕ → ℕ) (θ : ℕ → ℝ)
    (hX : ∀ i, (X i).Nonempty) (hθ : ∀ i, 0 ≤ θ i)
    (hrep : ∀ i, ∀ s ∈ X (i + 1), 2 ^ (j i) ≤ sumRepresentationCount (X i) s ∧
      sumRepresentationCount (X i) s < 2 ^ (j i + 1))
    (hdense : ∀ i, θ i * ((X i).card : ℝ) ^ 2 ≤
      (((X i) ×ˢ (X i)).filter (fun p => p.1 + p.2 ∈ X (i + 1))).card)
    (t : ℕ) (T : Finset E) (Y : Finset F) (hT : T.Nonempty) (hY : Y.Nonempty)
    (hTX : T ⊆ X t) (α : ℝ) (hα : 0 ≤ α) (hsize : α * (X t).card ≤ (T.card : ℝ))
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ X 0 ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      α * (∏ i ∈ Finset.range t, θ i / 2) * (X 0).card ≤ (A'.card : ℝ) ∧
      Y.card ≤ 2 ^ t * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  induction t generalizing T Y α c with
  | zero =>
    exact ⟨T, Y, hTX, Finset.Subset.refl _, hT, hY,
      by simpa only [Finset.range_zero, Finset.prod_empty, mul_one] using hsize,
      by simp, c, hrect⟩
  | succ t ih =>
    obtain ⟨T₀, Y₀, hT₀X, hY₀Y, hT₀, hY₀, hrow, hcol, c₀, hc₀⟩ :=
      duality_pullback_of_dense_dyadic_bin B (X t) (X (t + 1)) T Y
        (hX t) hTX hT hY (j t) (hrep t) α (θ t) hα hsize (hdense t) c hrect
    obtain ⟨A', Y', hAX, hYY₀, hA', hY', hrows, hcols, c', hc'⟩ :=
      ih T₀ Y₀ hT₀ hY₀ hT₀X (α * θ t / 2) (div_nonneg (mul_nonneg hα (hθ t)) (by norm_num)) hrow c₀ hc₀
    refine ⟨A', Y', hAX, hYY₀.trans hY₀Y, hA', hY', ?_, ?_, c', hc'⟩
    · rw [Finset.prod_range_succ]
      nlinarith only [hrows]
    · calc
        Y.card ≤ 2 * Y₀.card := hcol
        _ ≤ 2 * (2 ^ t * Y'.card) := Nat.mul_le_mul_left 2 hcols
        _ = _ := by rw [pow_succ]; ring

/-- Specializing rollback to the explicit Fourier thresholds. The factors
include the dyadic n+1 loss at every stage. -/
theorem spectral_duality_rollback {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (X : ℕ → Finset E) (j : ℕ → ℕ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ)
    (hX : ∀ i, (X i).Nonempty)
    (hrep : ∀ i, ∀ s ∈ X (i + 1), 2 ^ (j i) ≤ sumRepresentationCount (X i) s ∧
      sumRepresentationCount (X i) s < 2 ^ (j i + 1))
    (hpairs : ∀ i, dualityBiasThreshold ε (i + 1) * ((X i).card : ℝ) ^ 2 ≤
      (n + 1 : ℝ) * (((X i) ×ˢ (X i)).filter
        (fun p => p.1 + p.2 ∈ X (i + 1))).card)
    (t : ℕ) (T : Finset E) (Y : Finset F) (hT : T.Nonempty) (hY : Y.Nonempty)
    (hTX : T ⊆ X t) (α : ℝ) (hα : 0 ≤ α) (hsize : α * (X t).card ≤ (T.card : ℝ))
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ X 0 ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      α * (∏ i ∈ Finset.range t, dualityBiasThreshold ε (i + 1) / (2 * (n + 1))) *
        (X 0).card ≤ (A'.card : ℝ) ∧
      Y.card ≤ 2 ^ t * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hθ (i : ℕ) : 0 ≤ dualityBiasThreshold ε (i + 1) / (n + 1) := by
    unfold dualityBiasThreshold
    positivity
  have hdense (i : ℕ) : dualityBiasThreshold ε (i + 1) / (n + 1) *
      ((X i).card : ℝ) ^ 2 ≤ (((X i) ×ˢ (X i)).filter
        (fun p => p.1 + p.2 ∈ X (i + 1))).card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith only [hpairs i]
  simpa only [div_div, mul_comm (n + 1 : ℝ) 2] using
    duality_rollback B X j (fun i => dualityBiasThreshold ε (i + 1) / (n + 1))
      hX hθ hrep hdense t T Y hT hY hTX α hα hsize c hrect

end BinaryAdjacencyRank
