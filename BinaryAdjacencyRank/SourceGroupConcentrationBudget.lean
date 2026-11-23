module
public import BinaryAdjacencyRank.FiniteGroupErrorTails
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual source group variance bound gives one simultaneous
reference-group estimate with failure at most 1/(2 log r). The square-root
threshold has the literal source factor r*ell*g*log r. -/
theorem source_group_concentration_budget {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B : J → ℝ)
    (r ell h L σ : ℝ) (hr : 1 ≤ r) (hell : 1 ≤ ell) (hellr : ell ≤ r)
    (hh : 0 ≤ h) (hhr : h ≤ 2*r) (hL : 0 < L) (hσ : 0 ≤ σ) (hσr : σ ≤ 1/r^4)
    (hmean : ∀ j, |m j| ≤ B j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ 2*ell*h+(ell*h)^2*σ) :
    (∑ x, if ∃ j, B j+4*Real.sqrt (r*ell*(Fintype.card J:ℝ)*L) ≤ |Z j x|
      then μ x else 0) ≤ 1/(2*L) := by
  classical
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hellpos : 0 < ell := zero_lt_one.trans_le hell
  have hgpos : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hT : 0 < 4*Real.sqrt (r*ell*(Fintype.card J:ℝ)*L) := by positivity
  have hvar : 2*ell*h+(ell*h)^2*σ ≤ 8*r*ell := by
    have hfirst := mul_le_mul_of_nonneg_left hhr (show 0 ≤ 2*ell by positivity)
    have hprod : ell*h ≤ 2*r^2 := by
      have hh' := mul_le_mul hellr hhr hh hrpos.le
      nlinarith only [hh']
    have hsq := pow_le_pow_left₀ (mul_nonneg hellpos.le hh) hprod 2
    have hsecond := mul_le_mul hsq hσr hσ (by positivity : 0 ≤ (2*r^2)^2)
    have hid : (2*r^2)^2*(1/r^4) = 4 := by field_simp; ring
    rw [hid] at hsecond
    have hrE : 1 ≤ r*ell := by
      have hh' := mul_le_mul hr hell (by norm_num : (0:ℝ)≤1) hrpos.le
      simpa only [one_mul] using hh'
    nlinarith only [hfirst,hsecond,hrE]
  have htail := finite_group_error_union_bound μ hμ Z m B
    (fun _ => 2*ell*h+(ell*h)^2*σ) (fun _ => 4*Real.sqrt (r*ell*(Fintype.card J:ℝ)*L))
    hmean (fun _ => hT) hV
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at htail
  apply htail.trans
  calc
    _ ≤ (Fintype.card J:ℝ)*(8*r*ell/(4*Real.sqrt (r*ell*(Fintype.card J:ℝ)*L))^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hvar (sq_nonneg _)) hgpos.le
    _ = 1/(2*L) := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ r*ell*(Fintype.card J:ℝ)*L)]
      field_simp
      ring

/-- The simultaneous group deviation threshold is O(r sqrt(log r))
for the actual source position count ell*g at most 2r. -/
theorem source_group_deviation_scale_bound (r ell g L : ℝ)
    (hr : 0 ≤ r) (hell : 0 ≤ ell) (hg : 0 ≤ g) (hL : 0 ≤ L) (hpositions : ell*g ≤ 2*r) :
    4*Real.sqrt (r*ell*g*L) ≤ 6*r*Real.sqrt L := by
  have hprod : r*ell*g*L ≤ 2*r^2*L := by
    have hh := mul_le_mul_of_nonneg_left hpositions (mul_nonneg hr hL)
    nlinarith only [hh]
  have hroot := Real.sqrt_le_sqrt hprod
  have hroot' : Real.sqrt (2*r^2*L) = Real.sqrt 2*r*Real.sqrt L := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*r^2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
      Real.sqrt_sq_eq_abs,abs_of_nonneg hr]
  rw [hroot'] at hroot
  have htwo : Real.sqrt (2:ℝ) ≤ 3/2 := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤3/2)).mpr (by norm_num)
  have hh := mul_le_mul_of_nonneg_right htwo (mul_nonneg hr (Real.sqrt_nonneg L))
  nlinarith only [hroot,hh]
end BinaryAdjacencyRank
