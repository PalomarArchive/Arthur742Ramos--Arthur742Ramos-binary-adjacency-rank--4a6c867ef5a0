module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A linear finite exponent budget absorbs a scalar prefactor into
exponential decay, using the elementary lower bound exp(x) >= 1+x. -/
theorem scalar_exponential_decay_absorption (K a b θ : ℝ)
    (hK : K ≤ 1+(a-b)*θ) :
    K*Real.exp (-a*θ) ≤ Real.exp (-b*θ) := by
  calc
    _ ≤ Real.exp ((a-b)*θ)*Real.exp (-a*θ) :=
      mul_le_mul_of_nonneg_right (hK.trans (by simpa only [add_comm] using Real.add_one_le_exp ((a-b)*θ))) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The literal finite replacement error is exponentially small in the
row Fourier parameter, with an explicit absolute threshold. -/
theorem candidate_replacement_error_absorption (ε c z θ : ℝ)
    (hε : 0 ≤ ε) (hεbound : ε ≤ Real.exp (-θ/8))
    (hcz : θ ≤ 4*c*z) (hθ : 128 ≤ θ) :
    3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) ≤ Real.exp (-θ/16) := by
  let E := Real.exp (-θ/8)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ])
  have hη : Real.exp (-c*z/2) ≤ E := Real.exp_le_exp.mpr (by linarith only [hcz])
  have hprod : ε*Real.exp (-c*z/2) ≤ E := by
    calc
      _ ≤ E*E := mul_le_mul hεbound hη (Real.exp_pos _).le hE
      _ ≤ E := by nlinarith only [mul_nonneg hE (sub_nonneg.mpr hE₁)]
  have hh : 9*E ≤ Real.exp (-θ/16) := by
    have he₁ : -(1/8 : ℝ)*θ = -θ/8 := by ring
    have he₂ : -(1/16 : ℝ)*θ = -θ/16 := by ring
    simpa only [E,he₁,he₂] using scalar_exponential_decay_absorption 9 (1/8) (1/16) θ (by linarith only [hθ])
  linarith only [hεbound,hη,hprod,hh]
end BinaryAdjacencyRank
