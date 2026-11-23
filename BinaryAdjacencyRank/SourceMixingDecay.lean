module
public import BinaryAdjacencyRank.UniformRankFactorDecay
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The source small constants make the positive quadratic Fourier cost
fit inside one quarter of the dyadic logarithmic decay. -/
theorem source_quadratic_decay_budget (F L C c τ : ℝ)
    (hF : 0 < F) (hC : 0 ≤ C) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hcubic : F^3 ≤ 2*c^3*L) (hsmall : 16*C*c^3 ≤ τ) :
    2*C*F^2 ≤ τ*L/(4*F) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*F)).mpr
  have hm := mul_le_mul_of_nonneg_left hcubic (show 0 ≤ 8*C by positivity)
  have hs := mul_le_mul_of_nonneg_right hsmall hL
  nlinarith only [hm,hs]

/-- The density loss and quadratic Fourier cost leave at least half
the negative dyadic exponent under the manuscript's constant choices. -/
theorem source_combined_decay_exponent (b τ C F L : ℝ)
    (hF : 0 < F) (hL : 0 ≤ L) (hb : 3*b ≤ τ/4)
    (hquad : 2*C*F^2 ≤ τ*L/(4*F)) :
    -(τ-3*b)*L/F+2*C*F^2 ≤ -(τ/2)*L/F := by
  have hh := mul_le_mul_of_nonneg_right hb (div_nonneg hL hF.le)
  have hquad' : 2*C*F^2 ≤ (τ/4)*(L/F) := by convert hquad using 1 <;> field_simp <;> ring
  calc
    _ = -τ*(L/F)+3*b*(L/F)+2*C*F^2 := by ring
    _ ≤ -(τ/2)*(L/F) := by linarith only [hh,hquad']
    _ = _ := by ring

/-- The finite group-size denominator, including floor loss, turns the
source dyadic term into a uniform decaying logarithmic expression. -/
theorem source_mixing_group_ratio (a r z F L C τ b K ell : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F) (hL : 0 < L)
    (hK : 0 ≤ K) (hell : 0 < ell)
    (hgroup : a^4*r*Real.exp (-2*C*F^2)/L^8/2 ≤ ell)
    (hzupper : z ≤ K*a*r)
    (halower : (1/10 : ℝ)*Real.exp (-(b/F)*L) ≤ a)
    (hb : 3*b ≤ τ/4) (hquad : 2*C*F^2 ≤ τ*L/(4*F)) :
    z*F^2*Real.exp (-τ*L/F)/ell ≤
      (2000*K)*F^2*L^8*Real.exp (-(τ/2)*L/F) := by
  have hx : 0 < a^4*r*Real.exp (-2*C*F^2)/L^8/2 := by positivity
  have hratio : z/ell ≤ 2*K*L^8/(a^3*Real.exp (-2*C*F^2)) := by
    calc
      _ ≤ (K*a*r)/(a^4*r*Real.exp (-2*C*F^2)/L^8/2) :=
        div_le_div₀ (by positivity) hzupper hx hgroup
      _ = _ := by field_simp <;> ring
  have ha₃ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1/10)*Real.exp (-(b/F)*L)) halower 3
  have hapos : 0 < ((1/10 : ℝ)*Real.exp (-(b/F)*L))^3 := by positivity
  have hinv : 1/a^3 ≤ 1000*Real.exp ((3*b/F)*L) := by
    have hh := one_div_le_one_div_of_le hapos ha₃
    apply le_of_le_of_eq hh
    rw [mul_pow,← Real.exp_nat_mul]
    have heq : (3:ℝ)*(-(b/F)*L) = -((3*b/F)*L) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [heq,Real.exp_neg]
    field_simp
  have hfirst : z*F^2*Real.exp (-τ*L/F)/ell ≤
      2000*K*F^2*L^8*Real.exp (-(τ-3*b)*L/F+2*C*F^2) := by
    calc
      _ = (z/ell)*(F^2*Real.exp (-τ*L/F)) := by ring
      _ ≤ (2*K*L^8/(a^3*Real.exp (-2*C*F^2)))*(F^2*Real.exp (-τ*L/F)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (1/a^3)*(2*K*F^2*L^8*Real.exp (-τ*L/F)/Real.exp (-2*C*F^2)) := by ring
      _ ≤ (1000*Real.exp ((3*b/F)*L))*(2*K*F^2*L^8*Real.exp (-τ*L/F)/Real.exp (-2*C*F^2)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = _ := by
        have he : -(τ-3*b)*L/F+2*C*F^2 = (3*b/F)*L+(-τ*L/F)+2*C*F^2 := by ring
        rw [he,Real.exp_add,Real.exp_add,
          show -2*C*F^2 = -(2*C*F^2) by ring,Real.exp_neg]
        simp only [div_inv_eq_mul]
        ring

  exact hfirst.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (source_combined_decay_exponent b τ C F L hF hL.le hb hquad)) (by positivity))
end BinaryAdjacencyRank
