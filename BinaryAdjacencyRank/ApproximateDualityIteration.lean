module

public import BinaryAdjacencyRank.ApproximateDualityBase
public import BinaryAdjacencyRank.DualityRollback
public import BinaryAdjacencyRank.SpectralSignSelection

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Explicit finite-stage approximate duality. The initial rows have a uniform
absolute spectral bound and a global absolute bias; subsequent rows have
positive bias. At some growth-stopping stage i<t, BSG/PFR gives a rectangle,
which is pulled all the way back to the original row set. Every iteration loss
is displayed. Simplification to a uniform logarithmic estimate is separate. -/
theorem approximate_duality_at_growth_stop {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε : 0 < ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (i : ℕ) (A' : Finset E) (Y' : Finset F), i < t ∧
      A' ⊆ A ∧ Y' ⊆ Y ∧ A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (1 / (64 * Q * R ^ (12 : ℕ))) *
         (∏ k ∈ Finset.range i, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))) *
         A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold ε i ^ 2 * Y.card /
         (4 * R ^ (12 : ℕ)) ≤ (2 ^ i : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨X, j, hX₀, hX, _, hstep⟩ :=
    exists_biased_dyadic_chain B A Y hA hY n hambient ε hε hbias
  obtain ⟨i, hi, hstop⟩ := biased_dyadic_chain_has_growth_stop X (hX 0) K hK.le t hpower
  let κ := (n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)
  let Q := κ ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  have hτ : 0 < dualityBiasThreshold ε (i + 1) := dualityBiasThreshold_pos ε hε _
  have hκ : 0 < κ := div_pos (by positivity) hτ
  have hQ : 0 < Q := mul_pos (sq_pos_of_pos hκ) hK
  have hR : 0 < R := by dsimp [R]; positivity
  have hpairs : ((X i).card : ℝ) ^ 2 ≤ κ *
      (((X i) ×ˢ (X i)).filter (fun p => p.1 + p.2 ∈ X (i + 1))).card := by
    dsimp [κ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    nlinarith only [(hstep i).2.2.2.2]
  have hspectral : ∀ a ∈ X i, dualityBiasThreshold ε i * Y.card ≤
      |∑ y ∈ Y, binarySign (B a y)| := by
    cases i with
    | zero => simpa only [hX₀, dualityBiasThreshold_zero] using hspec
    | succ k =>
      intro a ha
      exact ((hstep k).2.2.2.1 a ha).trans (le_abs_self _)
  obtain ⟨T, Z, hTX, hZY, hT, hZ, hrow, hcol, c, hc⟩ :=
    approximate_duality_base_from_pair_concentration B (X i) (X (i + 1)) Y
      (hX i) hY κ K (dualityBiasThreshold ε i) hκ hK
      (dualityBiasThreshold_pos ε hε i).le hpairs hstop hspectral
  have hsize : (1 / (64 * Q * R ^ (12 : ℕ))) * (X i).card ≤ (T.card : ℝ) := by
    change (X i).card / (64 * Q * R ^ (12 : ℕ)) ≤ (T.card : ℝ) at hrow
    simpa only [one_div_mul_eq_div] using hrow
  obtain ⟨A', Y', hAX, hYZ, hA', hY', hrows, hcols, c', hc'⟩ :=
    spectral_duality_rollback B X j ε hε.le n hX
      (fun k => (hstep k).2.2.1) (fun k => (hstep k).2.2.2.2)
      i T Z hT hZ hTX (1 / (64 * Q * R ^ (12 : ℕ))) (by positivity) hsize c hc
  refine ⟨i, A', Y', hi, by simpa only [hX₀] using hAX,
    hYZ.trans hZY, hA', hY', ?_, ?_, c', hc'⟩
  · simpa only [hX₀] using hrows
  · change dualityBiasThreshold ε i ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
      (2 ^ i : ℝ) * Y'.card
    have hcolsR : (Z.card : ℝ) ≤ (2 ^ i : ℝ) * Y'.card := by exact_mod_cast hcols
    exact hcol.trans hcolsR

/-- Approximate duality for an absolute spectral set, with the initial
same-sign selection cost included in the row bound. -/
theorem approximate_duality_from_absolute_spectrum {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε : 0 < ε)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (i : ℕ) (A' : Finset E) (Y' : Finset F), i < t ∧
      A' ⊆ A ∧ Y' ⊆ Y ∧ A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (1 / (128 * Q * R ^ (12 : ℕ))) *
         (∏ k ∈ Finset.range i, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))) *
         A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold ε i ^ 2 * Y.card /
         (4 * R ^ (12 : ℕ)) ≤ (2 ^ i : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨A₀, hA₀A, hA₀, hhalf, hbias⟩ := exists_large_same_sign_bias B A Y hA ε hspec
  obtain ⟨i, A', Y', hi, hAA₀, hYY, hA', hY', hrow, hcol, c, hc⟩ :=
    approximate_duality_at_growth_stop B A₀ Y hA₀ hY n hambient ε hε hbias
      (fun a ha => hspec a (hA₀A ha)) K hK t hpower
  refine ⟨i, A', Y', hi, hAA₀.trans hA₀A, hYY, hA', hY', ?_, hcol, c, hc⟩
  let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  let P := ∏ k ∈ Finset.range i, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))
  have hQ : 0 < Q := by
    dsimp [Q]
    exact mul_pos (sq_pos_of_pos (div_pos (by positivity)
      (dualityBiasThreshold_pos ε hε _))) hK
  have hR : 0 < R := by dsimp [R]; positivity
  have hP : 0 ≤ P := Finset.prod_nonneg (fun k _ =>
    div_nonneg (dualityBiasThreshold_pos ε hε _).le (by positivity))
  have hcoef : 0 ≤ (1 / (64 * Q * R ^ (12 : ℕ))) * P := by positivity
  have hhalfR : (A.card : ℝ) ≤ 2 * A₀.card := by exact_mod_cast hhalf
  have hmul := mul_le_mul_of_nonneg_left hhalfR hcoef
  change (1 / (64 * Q * R ^ (12 : ℕ))) * P * A₀.card ≤ (A'.card : ℝ) at hrow
  change (1 / (128 * Q * R ^ (12 : ℕ))) * P * A.card ≤ (A'.card : ℝ)
  have hcoeff (q r : ℝ) : (1 / (128 * q * r ^ (12 : ℕ))) =
      (1 / (64 * q * r ^ (12 : ℕ))) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [hcoeff Q R]
  have hscale (a a₀ a' α p : ℝ) (ha : a ≤ 2 * a₀) (hα : 0 ≤ α * p)
      (hrow : α * p * a₀ ≤ a') : α / 2 * p * a ≤ a' := by
    nlinarith only [mul_le_mul_of_nonneg_left ha hα, hrow]
  exact hscale _ _ _ _ _ hhalfR hcoef hrow

end BinaryAdjacencyRank
