module
public import BinaryAdjacencyRank.PanelLoadErrors
public import BinaryAdjacencyRank.BinaryPanelTotals
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Switching panel pairs realizes every available even total, with
coordinate discrepancy bounded by the number of pairs. -/
theorem exists_panel_total_correction (k m t : ℕ)
    (ℓ : Fin k ⊕ Fin m → Fin t → ℤ)
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2 * (2 : ℤ) ^ (j : ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2 * (2 : ℤ) ^ k)
    (hℓ : ∀ j i, |(ℓ j i : ℝ) - (∑ a, (ℓ j a : ℝ)) / t| ≤ 1)
    (z : ℤ) (hz : |z| ≤ (m * 2 ^ k : ℕ)) :
    ∃ (δ : Fin k ⊕ Fin m → ℤ) (w : Fin t → ℤ),
      (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) ∧
      (∀ i, w i = ∑ j, δ j * ℓ j i) ∧
      (∑ i, w i) = 2 * z ∧
      ∀ i, |(w i : ℝ) - (2 * (z : ℝ)) / t| ≤ (k : ℝ) + m := by
  classical
  obtain ⟨a, b, ha, hb, hrep⟩ := exists_signed_binary_panel_total k m z hz
  let δ : Fin k ⊕ Fin m → ℤ := Sum.elim a b
  let w : Fin t → ℤ := fun i => ∑ j, δ j * ℓ j i
  have hδ (j : Fin k ⊕ Fin m) : δ j = -1 ∨ δ j = 0 ∨ δ j = 1 := by
    rcases j with j | j
    · exact ha j
    · exact hb j
  have hsum : (∑ i, w i) = 2 * z := by
    dsimp [w]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Fintype.sum_sum_type]
    simp only [δ, Sum.elim_inl, Sum.elim_inr, hlo, hhi]
    calc
      _ = 2 * ((∑ i, a i * (2 : ℤ) ^ (i : ℕ)) + (∑ i, b i) * (2 : ℤ) ^ k) := by
        have h₁ : (∑ i, a i * (2 * (2 : ℤ) ^ (i : ℕ))) = 2 * ∑ i, a i * (2 : ℤ) ^ (i : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have h₂ : (∑ i, b i * (2 * (2 : ℤ) ^ k)) = 2 * ((∑ i, b i) * (2 : ℤ) ^ k) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h₁, h₂]
        ring
      _ = 2 * z := by rw [hrep]
  have hδbound (j : Fin k ⊕ Fin m) : |(δ j : ℝ)| ≤ 1 := by
    rcases hδ j with h | h | h <;> rw [h] <;> norm_num
  have hmean : (∑ j, (δ j : ℝ) * ((∑ a, (ℓ j a : ℝ)) / t)) = 2 * (z : ℝ) / t := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    have hh : (∑ j, (δ j : ℝ) * ∑ a, (ℓ j a : ℝ)) = ∑ i, (w i : ℝ) := by
      simp only [w, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hh]
    exact_mod_cast hsum
  refine ⟨δ, w, hδ, fun _ => rfl, hsum, ?_⟩
  intro i
  have hh := panel_switch_load_discrepancy δ hδbound ℓ
    (fun j => (∑ a, (ℓ j a : ℝ)) / t) hℓ i
  rw [hmean] at hh
  simpa only [w, Int.cast_sum, Int.cast_mul, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] using hh

/-- Each paired low/high panel has exactly the three desired signed
controller changes from its opposite-choice baseline. -/
theorem exists_panel_pair_switch {I : Type*} (ℓ : I → ℤ) (q : ℤ)
    (hq : q = -1 ∨ q = 0 ∨ q = 1) :
    ∃ s : Bool → Bool, ∀ i,
      (∑ b : Bool, if s b then ℓ i else 0) - ℓ i = q * ℓ i := by
  rcases hq with hq | hq | hq
  · exact ⟨fun _ => false, by intro i; simp [hq]⟩
  · exact ⟨fun b => b, by intro i; simp [hq]⟩
  · exact ⟨fun _ => true, by intro i; simp [hq]; ring⟩

/-- The mean baseline controller load of a panel pair is at most one
sixteenth of its selected vertex count in the source side-size regime. -/
theorem panel_pair_baseline_mean_bound (t p q : ℝ) (ht : 0 < t)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hp : p ≤ t / 8) (hq : q ≤ t / 8) :
    2 * p * q / t ≤ (2 * (p + q)) / 16 := by
  apply (div_le_iff₀ ht).mpr
  have h₁ := mul_le_mul_of_nonneg_right hp hq₀
  have h₂ := mul_le_mul_of_nonneg_right hq hp₀
  nlinarith only [h₁, h₂]
end BinaryAdjacencyRank
