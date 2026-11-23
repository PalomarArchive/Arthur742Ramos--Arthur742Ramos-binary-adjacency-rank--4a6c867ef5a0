module

public import BinaryAdjacencyRank.BSGBridge
public import BinaryAdjacencyRank.SpectralDuality

public section
open scoped Classical Pointwise BigOperators
namespace BinaryAdjacencyRank

/-- The explicit BSG/PFR and small-span-duality base case behind [2,
Proposition 2.6]. This is a stopping-stage result, not the unproved iterative
approximate-duality theorem or the manuscript's small-spectrum conclusion. -/
theorem approximate_duality_base_from_pair_concentration {E F : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S : Finset E) (Y : Finset F) (hA : A.Nonempty) (hY : Y.Nonempty)
    (K C ε : ℝ) (hK : 0 < K) (hC : 0 < C) (hε : 0 ≤ ε)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (A.card : ℝ) / (64 * (K ^ 2 * C) * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (A'.card : ℝ) ∧
      ε ^ 2 * Y.card / (4 * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (Y'.card : ℝ) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨Z, hZA, hZ, hZlarge, hspan⟩ :=
    small_span_subset_of_pair_concentration A S hA K C hK hC hpairs hsmall
  obtain ⟨A', Y', hAZ, hYY, hA', hY', hhalf, hlarge, c, hc⟩ :=
    small_span_spectral_duality B Z Y hZ hY ε hε (fun x hx => hspec x (hZA hx))
  let R : ℝ := 2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)
  have hQ : 0 < K ^ 2 * C := mul_pos (sq_pos_of_pos hK) hC
  have hR : 0 < R := by dsimp [R]; positivity
  have hden : 0 < 32 * (K ^ 2 * C) * R ^ (12 : ℕ) := by positivity
  have hZpos : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have hWpos : (0 : ℝ) < Nat.card (Submodule.span (ZMod 2) (Z : Set E)) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Submodule.span (ZMod 2) (Z : Set E)))
  refine ⟨A', Y', hAZ.trans hZA, hYY, hA', hY', ?_, ?_, c, hc⟩
  · change (A.card : ℝ) / (64 * (K ^ 2 * C) * R ^ (12 : ℕ)) ≤ (A'.card : ℝ)
    have hhalfR : (Z.card : ℝ) / 2 ≤ A'.card := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hh : (Z.card : ℝ) ≤ 2 * A'.card := by exact_mod_cast hhalf
      nlinarith
    calc
      _ = ((A.card : ℝ) / (32 * (K ^ 2 * C) * R ^ (12 : ℕ))) / 2 := by
        rw [div_div]
        congr 1
        ring
      _ ≤ (Z.card : ℝ) / 2 := (div_le_div_iff_of_pos_right (by norm_num)).mpr hZlarge
      _ ≤ _ := hhalfR
  · change ε ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤ (Y'.card : ℝ)
    have hdenZ : 0 < 4 * R ^ (12 : ℕ) * (Z.card : ℝ) := by positivity
    calc
      _ = ε ^ 2 * Z.card * Y.card / (4 * R ^ (12 : ℕ) * (Z.card : ℝ)) := by
        field_simp
      _ ≤ ε ^ 2 * Z.card * Y.card /
          (Nat.card (Submodule.span (ZMod 2) (Z : Set E)) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hWpos hspan
      _ ≤ _ := hlarge

end BinaryAdjacencyRank
