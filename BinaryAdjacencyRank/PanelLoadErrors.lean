module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Ternary panel switches accumulate at most one unit of coordinate
error per panel pair, relative to the mean total change. -/
theorem panel_switch_load_discrepancy {J I : Type*} [Fintype J] [Fintype I]
    (δ : J → ℤ) (hδ : ∀ j, |(δ j : ℝ)| ≤ 1)
    (ℓ : J → I → ℤ) (m : J → ℝ)
    (hℓ : ∀ j i, |(ℓ j i : ℝ) - m j| ≤ 1) (i : I) :
    |(∑ j, (δ j : ℝ) * (ℓ j i : ℝ)) - ∑ j, (δ j : ℝ) * m j| ≤ Fintype.card J := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j, ((δ j : ℝ) * (ℓ j i : ℝ) - (δ j : ℝ) * m j)| ≤
      ∑ j, |(δ j : ℝ) * (ℓ j i : ℝ) - (δ j : ℝ) * m j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (hδ j) (hℓ j i) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = Fintype.card J := by simp

/-- Once the panels correct the total, the remaining controller target
has zero sum and size at most 2M plus the panel discrepancy. -/
theorem panel_residual_bound (t : ℕ) (ht : 0 < t) (u w : Fin t → ℤ)
    (hsum : (∑ i, w i) = ∑ i, u i) (M E : ℝ)
    (hu : ∀ i, |(u i : ℝ)| ≤ M)
    (hw : ∀ i, |(w i : ℝ) - (∑ k, (u k : ℝ)) / t| ≤ E) :
    (∑ i, (u i - w i)) = 0 ∧ ∀ i, |((u i - w i : ℤ) : ℝ)| ≤ 2 * M + E := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have htotal : |∑ k, (u k : ℝ)| ≤ (t : ℝ) * M := by
    calc
      _ ≤ ∑ k, |(u k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin t, M := Finset.sum_le_sum (fun k _ => hu k)
      _ = (t : ℝ) * M := by simp
  have hmean : |(∑ k, (u k : ℝ)) / t| ≤ M := by
    rw [abs_div, abs_of_pos htR]
    exact (div_le_iff₀ htR).mpr (by simpa [mul_comm] using htotal)
  refine ⟨by rw [Finset.sum_sub_distrib, hsum]; ring, ?_⟩
  intro i
  rw [Int.cast_sub]
  have heq : (u i : ℝ) - w i = (u i : ℝ) - (∑ k, (u k : ℝ)) / t -
      ((w i : ℝ) - (∑ k, (u k : ℝ)) / t) := by ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (hu i) hmean)) (hw i)).trans_eq (by ring))

/-- A panel error at most M leaves precisely the 3M transfer regime. -/
theorem panel_residual_three_mul_bound (t : ℕ) (ht : 0 < t) (u w : Fin t → ℤ)
    (hsum : (∑ i, w i) = ∑ i, u i) (M E : ℝ)
    (hu : ∀ i, |(u i : ℝ)| ≤ M)
    (hw : ∀ i, |(w i : ℝ) - (∑ k, (u k : ℝ)) / t| ≤ E) (hE : E ≤ M) :
    (∑ i, (u i - w i)) = 0 ∧ ∀ i, |((u i - w i : ℤ) : ℝ)| ≤ 3 * M := by
  obtain ⟨hs, hb⟩ := panel_residual_bound t ht u w hsum M E hu hw
  exact ⟨hs, fun i => (hb i).trans (by linarith only [hE])⟩
end BinaryAdjacencyRank
