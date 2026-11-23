module

public import BinaryAdjacencyRank.BankTraceCells

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The original binary spectral gap is at least lam when 0≤lam≤1. -/
theorem binary_spectral_gap_linear (lam : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    2 * Real.exp (-lam) - 1 ≤ 1 - lam := by
  have hpos : 0 < 1 + lam := by linarith only [hlam]
  have hexp : 1 + lam ≤ Real.exp lam := by simpa only [add_comm] using Real.add_one_le_exp lam
  have hrecip : Real.exp (-lam) ≤ 1 / (1 + lam) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos hexp
  have hnum : (1 : ℝ) ≤ (1 - lam / 2) * (1 + lam) := by
    have hh := mul_nonneg hlam (sub_nonneg.mpr hlam₁)
    nlinarith only [hh]
  have hbound : 1 / (1 + lam) ≤ 1 - lam / 2 := (div_le_iff₀ hpos).mpr hnum
  linarith only [hrecip, hbound]

/-- Absorb the trace numerator and denominator errors into the final
linear translated-character gap. -/
theorem trace_gap_linear_absorption (lam e ε : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (he : e ≤ lam / 2) (hε₀ : 0 ≤ ε) (hε : ε ≤ lam / 16) :
    (1 - lam + e + ε) / (1 - ε) ≤ 1 - lam / 4 := by
  apply traceCell_gap_absorption (1 - lam + e) ε (lam / 4)
  · positivity
  · linarith only [hlam₁]
  · exact hε₀
  · linarith only [hε]
  · linarith only [he]

/-- Exponentially small bank error and a trace dimension below θ/4 give
the stated exp(-θ/2) conditional small-spectrum bound. -/
theorem trace_small_error_absorption (θ d e : ℝ) (hθ : 16 ≤ θ) (hd₀ : 0 ≤ d)
    (hd : d ≤ Real.exp (θ / 4)) (he₀ : 0 ≤ e) (he : e ≤ Real.exp (-θ)) :
    let ε := d * (Real.exp (-θ) + e)
    0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ε / (1 - ε) ≤ Real.exp (-θ / 2) := by
  let ε := d * (Real.exp (-θ) + e)
  have hε₀ : 0 ≤ ε := mul_nonneg hd₀ (add_nonneg (Real.exp_pos _).le he₀)
  have hε : ε ≤ 2 * Real.exp (-3 * θ / 4) := by
    calc
      _ ≤ Real.exp (θ / 4) * (2 * Real.exp (-θ)) :=
        mul_le_mul hd (by linarith only [he]) (by positivity) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hdecay : Real.exp (-3 * θ / 4) ≤ 1 / 4 := by
    have hh : 4 ≤ Real.exp (3 * θ / 4) := by linarith only [Real.add_one_le_exp (3 * θ / 4), hθ]
    have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hh
    have heq : Real.exp (-3 * θ / 4) = 1 / Real.exp (3 * θ / 4) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [heq]
    exact hr
  have hhalf : ε ≤ 1 / 2 := by linarith only [hε, hdecay]
  have hden : 0 < 1 - ε := by linarith only [hhalf]
  have hratio : ε / (1 - ε) ≤ 2 * ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr hhalf)]
  have hfour : 4 ≤ Real.exp (θ / 4) := by linarith only [Real.add_one_le_exp (θ / 4), hθ]
  have hfinal : 4 * Real.exp (-3 * θ / 4) ≤ Real.exp (-θ / 2) := by
    calc
      _ ≤ Real.exp (θ / 4) * Real.exp (-3 * θ / 4) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have htwice : 2 * ε ≤ 4 * Real.exp (-3 * θ / 4) := by linarith only [hε]
  exact ⟨hε₀, hhalf, hratio.trans (htwice.trans hfinal)⟩

end BinaryAdjacencyRank
