module
public import BinaryAdjacencyRank.QuadraticCalibration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An explicit finite small-reserve regime gives the required nonnegative
calibration root, with its quantitative size bound. -/
theorem exists_reserve_calibration_root (h t s b : ℕ) (hh : 16 ≤ h)
    (ht : (t : ℝ) ≤ (h : ℝ) / 4)
    (hsmall : (s : ℝ) + b ≤ (h : ℝ) / 1000)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β ≤ (b : ℝ) / 16) :
    let A₀ := ((h : ℝ) + t - 1) / 2
    let d₀ := A₀ + (s : ℝ) / 2 + β
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 4 * (s : ℝ) ^ 2 / h + 16 * b ∧
      ((h : ℝ) - s - b - p) * (d₀ + p) - h * A₀ +
        (s : ℝ) * t / 2 + 2 * t * β + p * t = 0 := by
  let A₀ := ((h : ℝ) + t - 1) / 2
  let d₀ := A₀ + (s : ℝ) / 2 + β
  let B := (h : ℝ) - s - b - d₀ + t
  let A := -((1 / 2 : ℝ) * s * (1 - s) - (b : ℝ) * (A₀ + s / 2) +
    ((h : ℝ) - s - b + 2 * t) * β)
  have hhR : (16 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) < h := by linarith only [hhR]
  have hs₀ : (0 : ℝ) ≤ s := by positivity
  have hb₀ : (0 : ℝ) ≤ b := by positivity
  have ht₀ : (0 : ℝ) ≤ t := by positivity
  have hs : (s : ℝ) ≤ (h : ℝ) / 1000 := by linarith only [hsmall, hb₀]
  have hb : (b : ℝ) ≤ (h : ℝ) / 1000 := by linarith only [hsmall, hs₀]
  have hA₀low : (h : ℝ) / 4 ≤ A₀ := by dsimp [A₀]; linarith only [hhR, ht₀]
  have hA₀high : A₀ + (s : ℝ) / 2 ≤ 2 * h := by dsimp [A₀]; linarith only [ht, hs, hh₀]
  have hfirst : (s : ℝ) * (1 - s) ≤ 0 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst s; norm_num
    · have h₁ : (1 : ℝ) ≤ s := by exact_mod_cast h
      nlinarith only [hs₀, h₁]
  have hcoef₀ : 0 ≤ (h : ℝ) - s - b + 2 * t := by linarith only [hsmall, hh₀, ht₀]
  have hcoef : (h : ℝ) - s - b + 2 * t ≤ 3 * h / 2 := by linarith only [ht, hs₀, hb₀]
  have hβterm : ((h : ℝ) - s - b + 2 * t) * β ≤ 3 * h * b / 32 := by
    have h₁ := mul_le_mul_of_nonneg_right hcoef hβ₀
    have h₂ := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 3 * h / 2)
    nlinarith only [h₁, h₂]
  have hA : 0 ≤ A := by
    have h₁ := mul_le_mul_of_nonneg_left hA₀low hb₀
    dsimp [A]
    nlinarith only [hfirst, h₁, hβterm, mul_nonneg (show (0 : ℝ) ≤ h by positivity) hb₀]
  have hAbound : A ≤ (s : ℝ) ^ 2 / 2 + 2 * h * b := by
    have h₁ := mul_le_mul_of_nonneg_left hA₀high hb₀
    have h₂ := mul_nonneg hcoef₀ hβ₀
    dsimp [A]
    nlinarith only [h₁, h₂, hs₀]
  have hB : (h : ℝ) / 4 ≤ B := by dsimp [B, d₀, A₀]; linarith only [hsmall, hβ, ht₀]
  have hBpos : 0 < B := by linarith only [hB, hh₀]
  have hAsmall : 4 * A ≤ B ^ 2 := by
    have hs₂ : (s : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 / 1000000 := by
      nlinarith only [mul_self_le_mul_self hs₀ hs]
    have hb₂ := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * h by positivity)
    have hB₂ := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ h / 4) hB
    nlinarith only [hAbound, hs₂, hb₂, hB₂]
  obtain ⟨p, hp, hpsize, hroot⟩ := exists_small_quadratic_root A B hA hBpos hAsmall
  refine ⟨p, hp, ?_, ?_⟩
  · have h₁ : 2 * A / B ≤ 8 * A / h := by
      apply (div_le_div_iff₀ hBpos hh₀).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hB hA]
    have h₂ : 8 * A / h ≤ 4 * (s : ℝ) ^ 2 / h + 16 * b := by
      apply (div_le_iff₀ hh₀).mpr
      rw [add_mul, div_mul_cancel₀ _ hh₀.ne']
      nlinarith only [hAbound]
    exact hpsize.trans (h₁.trans h₂)
  · have heq : ((h : ℝ) - s - b - p) * (d₀ + p) - h * A₀ +
        (s : ℝ) * t / 2 + 2 * t * β + p * t = -A + B * p - p ^ 2 := by
      dsimp [A, B, d₀, A₀]
      ring
    exact heq.trans hroot
end BinaryAdjacencyRank
