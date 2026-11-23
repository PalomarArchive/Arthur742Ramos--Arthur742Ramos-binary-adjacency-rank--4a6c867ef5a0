module
public import BinaryAdjacencyRank.CalibrationParameters
public import BinaryAdjacencyRank.ReserveCenterRounding
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite calibration with the manuscript parities: the two nominal
centers are within absolute constants of one even target degree, all
ordinary neighbor counts are feasible, and fixed vertices have the
required quantitative bound. -/
theorem exists_even_reserve_calibration (h t s b : ℕ) (hh : 16 ≤ h)
    (ht : (t : ℝ) ≤ (h : ℝ) / 4)
    (hsmall : (s : ℝ) + b ≤ (h : ℝ) / 1000)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β ≤ (b : ℝ) / 16) :
    ∃ p₀ d : ℕ, Even (h + t + s + b + p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀ : ℝ) ≤ 4 * (s : ℝ) ^ 2 / h + 16 * b + 1 ∧
      |(d : ℝ) - (((h : ℝ) + t - 1) / 2 + (s : ℝ) / 2 + β + p₀)| ≤ 1 ∧
      |(((h : ℝ) + t - 1) / 2 +
        (((s : ℝ) + b + p₀) * d - (s : ℝ) * t / 2 - 2 * t * β - (p₀ : ℝ) * t) / h) - d| ≤ 2 := by
  obtain ⟨p, hp, hpsize, hroot⟩ := exists_reserve_calibration_root h t s b hh ht hsmall β hβ₀ hβ
  have hhR : (16 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) < h := by linarith only [hhR]
  have hs₀ : (0 : ℝ) ≤ s := by positivity
  have hb₀ : (0 : ℝ) ≤ b := by positivity
  have ht₀ : (0 : ℝ) ≤ t := by positivity
  have hs : (s : ℝ) ≤ (h : ℝ) / 1000 := by linarith only [hsmall, hb₀]
  have hb : (b : ℝ) ≤ (h : ℝ) / 1000 := by linarith only [hsmall, hs₀]
  have hs₂ : (s : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 / 1000000 := by
    nlinarith only [mul_self_le_mul_self hs₀ hs]
  have hterm : 4 * (s : ℝ) ^ 2 / h ≤ (h : ℝ) / 100000 := by
    apply (div_le_iff₀ hh₀).mpr
    nlinarith only [hs₂]
  have hpH : p ≤ 17 * (h : ℝ) / 1000 := by linarith only [hpsize, hterm, hb]
  obtain ⟨p₀, hp₀par, hp₀round⟩ := exists_nat_parity_rounding p hp (h + t + s + b)
  have hq₀ : (0 : ℝ) ≤ p₀ := by positivity
  have hqbound : (p₀ : ℝ) ≤ p + 1 := by have := (abs_le.mp hp₀round).2; linarith only [this]
  have hS : (s : ℝ) + b + p₀ ≤ h := by linarith only [hsmall, hqbound, hpH, hhR]
  let A₀ := ((h : ℝ) + t - 1) / 2
  let d₀ := A₀ + (s : ℝ) / 2 + β
  have hcenter₀ : 0 ≤ d₀ + p₀ := by dsimp [d₀, A₀]; linarith only [hhR, ht₀, hs₀, hβ₀, hq₀]
  obtain ⟨d, hdpar, hdround⟩ := exists_nat_parity_rounding (d₀ + p₀) hcenter₀ 0
  have hdr := abs_le.mp hdround
  have hdlo : (t : ℝ) ≤ d := by dsimp [d₀, A₀] at hdr; linarith only [hdr.1, hhR, ht, hs₀, hβ₀, hq₀]
  have hdhi : (d : ℝ) ≤ h := by dsimp [d₀, A₀] at hdr; linarith only [hdr.2, hhR, ht, hs, hb, hβ, hqbound, hpH]
  refine ⟨p₀, d, hp₀par, (by simpa using hdpar), by exact_mod_cast hdlo,
    by exact_mod_cast hdhi, ?_, hdround, ?_⟩
  · linarith only [hqbound, hpsize]
  · let B := (h : ℝ) - s - b - d₀ + t
    have hB₀ : 0 ≤ B := by dsimp [B, d₀, A₀]; linarith only [hsmall, hβ, ht₀, hhR]
    have hB : B ≤ 3 * (h : ℝ) / 4 := by dsimp [B, d₀, A₀]; linarith only [ht, hhR, hs₀, hb₀, hβ₀]
    have hnum : |B| + 2 * |p| + 1 ≤ (h : ℝ) := by
      rw [abs_of_nonneg hB₀, abs_of_nonneg hp]
      linarith only [hB, hpH, hhR]
    have hratio : (|B| + 2 * |p| + 1) / h ≤ 1 := (div_le_one hh₀).mpr hnum
    have hc := reserve_nominal_center_rounding_bound (h : ℝ) t s b β p p₀ d hh₀ hroot hp₀round hdround
      (by positivity) hS
    change _ ≤ (|B| + 2 * |p| + 1) / h + 1 at hc
    linarith only [hc, hratio]
end BinaryAdjacencyRank
