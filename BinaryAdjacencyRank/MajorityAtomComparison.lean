module
public import BinaryAdjacencyRank.ClassifiedFourierSum
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The total counting Fourier magnitude bounds every physical atom. -/
theorem fourier_atom_upper_of_total_magnitude {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (C : ℝ)
    (h : (∑ L : Module.Dual (ZMod 2) E, |∑ x : E, μ x * binarySign (L x)|) ≤ C) (v : E) :
    μ v ≤ C / Fintype.card E := by
  have hcard : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hcard).mpr
  have hinv := counting_fourier_inversion μ v
  rw [binary_dual_card] at hinv
  calc
    _ = ∑ L : Module.Dual (ZMod 2) E, (∑ x : E, μ x * binarySign (L x)) * binarySign (L v) :=
      (mul_comm _ _).trans hinv
    _ ≤ ∑ L : Module.Dual (ZMod 2) E, |∑ x : E, μ x * binarySign (L x)| := by
      apply Finset.sum_le_sum
      intro L _
      have hh := le_abs_self ((∑ x : E, μ x * binarySign (L x)) * binarySign (L v))
      simpa only [abs_mul, binarySign_abs, mul_one] using hh
    _ ≤ C := h

/-- Removing the normalized zero character converts a total Fourier-magnitude
bound into a two-sided relative estimate on every atom. -/
theorem fourier_atom_error_of_total_magnitude {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) (ε : ℝ)
    (h : (∑ L : Module.Dual (ZMod 2) E, |∑ x : E, μ x * binarySign (L x)|) ≤ 1 + ε) (v : E) :
    |(Fintype.card E : ℝ) * μ v - 1| ≤ ε := by
  classical
  have hz : |∑ x : E, μ x * binarySign ((0 : Module.Dual (ZMod 2) E) x)| = 1 := by
    simp [binarySign, hmass]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Module.Dual (ZMod 2) E))
    (fun L => |∑ x : E, μ x * binarySign (L x)|) (Finset.mem_univ 0)
  rw [hz] at hs
  exact (fourier_atom_error_bound μ hmass v).trans (by linarith only [h, hs])

/-- The majority-defect count and coefficient bounds give the source atom
upper estimate, with the exceptional factor outside the small relative error. -/
theorem majority_classified_atom_upper {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell a w : ℕ) (level : Module.Dual (ZMod 2) E → Fin (ell + 1))
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ (2 : ℝ) ^ (w * (ell - 1)))
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (w * (ell - 1) + a * (j.val + 1)))
    (hF : ∀ L, level L ≠ 0 →
      |∑ x : E, μ x * binarySign (L x)| ≤ M * δ ^ (level L).val + e)
    (hbudget : 2 * M * ell * (2 : ℝ) ^ a * δ + Fintype.card E * e ≤ ε) (v : E) :
    μ v ≤ (2 : ℝ) ^ (w * (ell - 1)) * (1 + ε) / Fintype.card E := by
  have hsum := classified_fourier_magnitude_sum ell a w level
    (fun L => ∑ x : E, μ x * binarySign (L x)) M δ e hM hδ he hsmall hcount₀ hcount
    (fun L _ => probability_fourier_abs_le_one μ hμ hmass L) hF
  rw [binary_dual_card] at hsum
  have hQ : 1 ≤ (2 : ℝ) ^ (w * (ell - 1)) := one_le_pow₀ (by norm_num)
  have hqe := mul_le_mul_of_nonneg_right hQ
    (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card E) he)
  have hb := mul_le_mul_of_nonneg_left hbudget (by positivity : 0 ≤ (2 : ℝ) ^ (w * (ell - 1)))
  apply fourier_atom_upper_of_total_magnitude μ _ _ v
  nlinarith only [hsum, hqe, hb]
/-- Zero exceptional dimension gives both sides of the source atom estimate,
including a lower bound on every nonempty nominal event. -/
theorem majority_classified_zero_dimension_atom {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell a : ℕ) (level : Module.Dual (ZMod 2) E → Fin (ell + 1))
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ 1)
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (a * (j.val + 1)))
    (hF : ∀ L, level L ≠ 0 →
      |∑ x : E, μ x * binarySign (L x)| ≤ M * δ ^ (level L).val + e)
    (hbudget : 2 * M * ell * (2 : ℝ) ^ a * δ + Fintype.card E * e ≤ ε) (v : E) :
    |(Fintype.card E : ℝ) * μ v - 1| ≤ ε := by
  have hsum := classified_fourier_magnitude_sum ell a 0 level
    (fun L => ∑ x : E, μ x * binarySign (L x)) M δ e hM hδ he hsmall
    (by simpa only [zero_mul, pow_zero] using hcount₀)
    (by simpa only [zero_mul, zero_add] using hcount)
    (fun L _ => probability_fourier_abs_le_one μ hμ hmass L) hF
  rw [binary_dual_card] at hsum
  simp only [zero_mul, pow_zero, mul_one, one_mul] at hsum
  exact fourier_atom_error_of_total_magnitude μ hmass ε (by linarith only [hsum, hbudget]) v
end BinaryAdjacencyRank
