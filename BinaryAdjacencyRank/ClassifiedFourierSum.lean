module
public import BinaryAdjacencyRank.MajorityErrorSum
public import BinaryAdjacencyRank.FourierAtomBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Sum the actual character magnitudes by majority defect, keeping the
exceptional zero-defect class separate from all positive defects. -/
theorem classified_fourier_magnitude_sum {Λ : Type*} [Fintype Λ]
    (ell a w : ℕ) (level : Λ → Fin (ell + 1)) (F : Λ → ℝ)
    (M δ e : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ (2 : ℝ) ^ (w * (ell - 1)))
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (w * (ell - 1) + a * (j.val + 1)))
    (hF₀ : ∀ L, level L = 0 → |F L| ≤ 1)
    (hF : ∀ L, level L ≠ 0 → |F L| ≤ M * δ ^ (level L).val + e) :
    (∑ L, |F L|) ≤ (2 : ℝ) ^ (w * (ell - 1)) +
      2 * (2 : ℝ) ^ (w * (ell - 1)) * M * ell * (2 : ℝ) ^ a * δ +
      Fintype.card Λ * e := by
  classical
  let g : Fin (ell + 1) → ℝ := fun j => if j = 0 then 1 else M * δ ^ j.val
  have hp (L : Λ) : |F L| ≤ g (level L) + e := by
    by_cases h : level L = 0
    · simpa only [g, h, ite_true] using (hF₀ L h).trans (le_add_of_nonneg_right he)
    · simpa only [g, h, ite_false] using hF L h
  have hgroup : (∑ L : Λ, g (level L)) =
      ∑ j : Fin (ell + 1), ((Finset.univ.filter (fun L => level L = j)).card : ℝ) * g j := by
    rw [← Finset.sum_fiberwise Finset.univ level (fun L => g (level L))]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ _L ∈ Finset.univ.filter (fun L => level L = j), g j :=
        Finset.sum_congr rfl (fun L hL => congrArg g (Finset.mem_filter.mp hL).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpositive : (∑ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) * g j.succ) ≤
      2 * (2 : ℝ) ^ (w * (ell - 1)) * M * ell * (2 : ℝ) ^ a * δ := by
    calc
      _ ≤ ∑ j : Fin ell, (ell.choose (j.val + 1) : ℝ) *
          (2 : ℝ) ^ (w * (ell - 1) + a * (j.val + 1)) * M * δ ^ (j.val + 1) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [g, Fin.succ_ne_zero, ite_false, Fin.val_succ]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcount j) (mul_nonneg hM (pow_nonneg hδ _))
      _ = ∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) *
          (2 : ℝ) ^ (w * (ell - 1) + a * (j + 1)) * M * δ ^ (j + 1) :=
        Fin.sum_univ_eq_sum_range (fun j => (ell.choose (j + 1) : ℝ) *
          (2 : ℝ) ^ (w * (ell - 1) + a * (j + 1)) * M * δ ^ (j + 1)) ell
      _ ≤ _ := majority_error_sum_bound ell a w M δ hM hδ hsmall
  calc
    _ ≤ ∑ L : Λ, (g (level L) + e) := Finset.sum_le_sum (fun L _ => hp L)
    _ = (∑ L : Λ, g (level L)) + Fintype.card Λ * e := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((Finset.univ.filter (fun L => level L = 0)).card : ℝ) +
        ∑ j : Fin ell, ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) * g j.succ) +
        Fintype.card Λ * e := by rw [hgroup, Fin.sum_univ_succ]; simp only [g, ite_true, mul_one]
    _ ≤ _ := add_le_add (add_le_add hcount₀ hpositive) le_rfl
end BinaryAdjacencyRank
