module
public import BinaryAdjacencyRank.SourceDegreeTailBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Each half-exposure of a large neighborhood has inverse-polynomial
failure, while their combined degree error retains the same absolute
square-root bound after calibration. -/
theorem source_split_degree_tail_budget (r δ η : ℝ) (N₁ N₂ : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hNr₁ : (N₁:ℝ) ≤ 3*r/2) (hNr₂ : (N₂:ℝ) ≤ 3*r/2)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    16*Real.sqrt (r*Real.log r)+((N₁+N₂:ℕ):ℝ)*δ+3 ≤
      20*Real.sqrt (r*Real.log r) ∧
    (2*(η+2*Real.exp (-(8*Real.sqrt (r*Real.log r))^2/(4*(N₁:ℝ)))))+
      (2*(η+2*Real.exp (-(8*Real.sqrt (r*Real.log r))^2/(4*(N₂:ℝ))))) ≤
        12*Real.exp (-10*Real.log r) := by
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hN : ((N₁+N₂:ℕ):ℝ) ≤ 3*r := by exact_mod_cast (show (N₁:ℝ)+(N₂:ℝ) ≤ 3*r by linarith only [hNr₁,hNr₂])
  have hbudget := source_degree_tail_budget r δ η (N₁+N₂) hr hL (by omega) hN hδ hδr hη
  have htail (N : ℕ) (hNp : 0 < N) (hNr : (N:ℝ) ≤ 3*r/2) :
      Real.exp (-(8*Real.sqrt (r*Real.log r))^2/(4*(N:ℝ))) ≤ Real.exp (-10*Real.log r) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < 4*(N:ℝ))).mpr
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hr.le hL₀)]
    have hh := mul_le_mul_of_nonneg_right hNr hL₀
    nlinarith only [hh,mul_nonneg hr.le hL₀]
  have hη' : η ≤ Real.exp (-10*Real.log r) := hη.trans (Real.exp_le_exp.mpr (by linarith only [hL₀]))
  refine ⟨by linarith only [hbudget.1,hbudget.2.2],?_⟩
  linarith only [htail N₁ hN₁ hNr₁,htail N₂ hN₂ hNr₂,hη']
end BinaryAdjacencyRank
