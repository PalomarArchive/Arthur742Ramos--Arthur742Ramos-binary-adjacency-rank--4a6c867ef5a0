module
public import BinaryAdjacencyRank.ReplacementErrorBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Explicit finite absorption of both deterministic incidence-Fourier
errors. The packet dimension, row count, moment and ambient cardinalities
enter only through the three displayed exponential budgets. -/
theorem incidence_fourier_exponential_budget (ell a q nominal frequencies : ℕ) (θ M Z : ℝ)
    (hθ : 128 ≤ θ) (hM : 0 ≤ M) (hZ : 1/2 ≤ Z)
    (hell : (ell : ℝ)*(2 : ℝ)^a ≤ Real.exp ((1/16 : ℝ)*θ))
    (hmoment : M ≤ Real.exp ((1/16 : ℝ)*θ))
    (hcards : (nominal : ℝ)*frequencies ≤ Real.exp ((1/2 : ℝ)*θ*q-(1/4 : ℝ)*θ)) :
    (ell : ℝ)*((2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ)) ≤ 1/2 ∧
    2*(M/Z)*ell*(2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ)+
      (nominal : ℝ)*((frequencies : ℝ)*Real.exp (-(1/2 : ℝ)*θ)^q/Z) ≤
        Real.exp (-(1/8 : ℝ)*θ) := by
  have hZpos : 0 < Z := by linarith only [hZ]
  have hratio : M/Z ≤ 2*Real.exp ((1/16 : ℝ)*θ) := by
    apply (div_le_iff₀ hZpos).mpr
    have hh := mul_le_mul_of_nonneg_left hZ (Real.exp_pos ((1/16 : ℝ)*θ)).le
    nlinarith only [hh,hmoment]
  have hsmall : (ell : ℝ)*((2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ)) ≤
      Real.exp (-(7/16 : ℝ)*θ) := by
    calc
      _ = ((ell : ℝ)*(2 : ℝ)^a)*Real.exp (-(1/2 : ℝ)*θ) := by ring
      _ ≤ Real.exp ((1/16 : ℝ)*θ)*Real.exp (-(1/2 : ℝ)*θ) :=
        mul_le_mul_of_nonneg_right hell (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsmall' : 2*Real.exp (-(7/16 : ℝ)*θ) ≤ 1 := by
    simpa only [neg_zero,zero_mul,Real.exp_zero] using
      scalar_exponential_decay_absorption 2 (7/16) 0 θ (by linarith only [hθ])
  have hfirst : 2*(M/Z)*ell*(2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ) ≤
      4*Real.exp (-(3/8 : ℝ)*θ) := by
    calc
      _ = 2*(M/Z)*((ell : ℝ)*(2 : ℝ)^a)*Real.exp (-(1/2 : ℝ)*θ) := by ring
      _ ≤ 2*(2*Real.exp ((1/16 : ℝ)*θ))*Real.exp ((1/16 : ℝ)*θ)*Real.exp (-(1/2 : ℝ)*θ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hell
          (by positivity) (by positivity)
      _ = _ := by
        rw [show 2*(2*Real.exp ((1/16 : ℝ)*θ))*Real.exp ((1/16 : ℝ)*θ)*Real.exp (-(1/2 : ℝ)*θ) =
          4*(Real.exp ((1/16 : ℝ)*θ)*Real.exp ((1/16 : ℝ)*θ)*Real.exp (-(1/2 : ℝ)*θ)) by ring]
        rw [← Real.exp_add,← Real.exp_add]
        congr 2
        ring
  have hpow : Real.exp (-(1/2 : ℝ)*θ)^q = Real.exp (-(1/2 : ℝ)*θ*q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsecond : (nominal : ℝ)*((frequencies : ℝ)*Real.exp (-(1/2 : ℝ)*θ)^q/Z) ≤
      2*Real.exp (-(1/4 : ℝ)*θ) := by
    rw [hpow]
    have hnum : (nominal : ℝ)*frequencies*Real.exp (-(1/2 : ℝ)*θ*q) ≤
        Real.exp (-(1/4 : ℝ)*θ) := by
      calc
        _ ≤ Real.exp ((1/2 : ℝ)*θ*q-(1/4 : ℝ)*θ)*Real.exp (-(1/2 : ℝ)*θ*q) :=
          mul_le_mul_of_nonneg_right hcards (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hZpos).mpr
    have hh := mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-(1/4 : ℝ)*θ)).le
    nlinarith only [hnum,hh]
  have habs₁ : 8*Real.exp (-(3/8 : ℝ)*θ) ≤ Real.exp (-(1/8 : ℝ)*θ) :=
    scalar_exponential_decay_absorption 8 (3/8) (1/8) θ (by linarith only [hθ])
  have habs₂ : 4*Real.exp (-(1/4 : ℝ)*θ) ≤ Real.exp (-(1/8 : ℝ)*θ) :=
    scalar_exponential_decay_absorption 4 (1/4) (1/8) θ (by linarith only [hθ])
  constructor
  · linarith only [hsmall,hsmall']
  · linarith only [hfirst,hsecond,habs₁,habs₂]
end BinaryAdjacencyRank
