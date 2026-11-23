module
public import BinaryAdjacencyRank.ProtectedSumsetCount
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The actual forbidden protected sumset has the source logarithmic
entropy, retaining the exact trace dimension and spectrum exponent. -/
theorem protected_double_sumset_exponential_card_bound {E : Type*}
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) E) (S : Finset E) (n κ z : ℝ)
    (hdim : (Module.finrank (ZMod 2) D : ℝ) ≤ n)
    (hS : (S.card : ℝ) ≤ Real.exp (κ*z)) :
    (((D:Set E).toFinset+S+S).card : ℝ) ≤ Real.exp (n*Real.log 2+2*κ*z) := by
  classical
  have hcard := protected_double_sumset_card_bound D S
  have hcard' : (((D:Set E).toFinset+S+S).card : ℝ) ≤
      (2:ℝ)^Module.finrank (ZMod 2) D*(S.card:ℝ)^2 := by exact_mod_cast hcard
  have hpow : (2:ℝ)^Module.finrank (ZMod 2) D ≤ Real.exp (n*Real.log 2) := by
    have heq : (2:ℝ)^Module.finrank (ZMod 2) D = Real.exp ((Module.finrank (ZMod 2) D:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [heq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdim (Real.log_nonneg (by norm_num)))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card) hS 2
  calc
    _ ≤ (2:ℝ)^Module.finrank (ZMod 2) D*(S.card:ℝ)^2 := hcard'
    _ ≤ Real.exp (n*Real.log 2)*Real.exp (κ*z)^2 := mul_le_mul hpow hsq (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [pow_two,← Real.exp_add,← Real.exp_add]; congr 1; ring
end BinaryAdjacencyRank
