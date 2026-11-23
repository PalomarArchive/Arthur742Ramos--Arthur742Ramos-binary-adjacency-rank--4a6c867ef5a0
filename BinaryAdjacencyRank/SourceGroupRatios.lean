module
public import BinaryAdjacencyRank.UniformCubicSquare
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source group and Fourier scales have an exact useful ratio:
the group is smaller by a cubic density factor and eight logarithms. -/
theorem source_group_spectrum_ratio (a r z F E c L : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hE : 0 < E) (hc : 0 < c) (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)/(c*z*E/F) ≤ a^3*F*E/(c*L^8) := by
  have hratio : a*r/z ≤ 1 := (div_le_one hz).mpr har
  have hpos : 0 ≤ a^3*F*E/(c*L^8) := by positivity
  calc
    _ = (a*r/z)*(a^3*F*E/(c*L^8)) := by field_simp <;> ring
    _ ≤ 1*(a^3*F*E/(c*L^8)) := mul_le_mul_of_nonneg_right hratio hpos
    _ = _ := one_mul _

/-- The source s-star estimate retains two density factors, so the
record dimension does not require a crude lower bound for group size. -/
theorem source_group_record_ratio (a r z E L : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hE : 0 ≤ E)
    (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)*(r*L/z)/z ≤ a^2*E^2/L^7 := by
  have hratio : 0 ≤ a*r/z := by positivity
  have hratio₁ : a*r/z ≤ 1 := (div_le_one hz).mpr har
  have hs : (a*r/z)^2 ≤ 1 := by nlinarith only [hratio,hratio₁]
  calc
    _ = (a*r/z)^2*(a^2*E^2/L^7) := by field_simp <;> ring
    _ ≤ 1*(a^2*E^2/L^7) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := one_mul _

/-- The entropy and moment ratio loses only six logarithms, retaining
one density factor and the quadratic Fourier decay. -/
theorem source_group_entropy_ratio (a r z F E c L : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hE : 0 < E) (hc : 0 < c) (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)*(r*L/z+L)^2/(c*z*E/F) ≤ 4*a*F*E/(c*L^6) := by
  have hratio : r/z ≤ 1/a := by
    apply (div_le_div_iff₀ hz ha).mpr
    nlinarith only [har]
  have hs : r*L/z+L ≤ 2*L/a := by
    have hh := mul_le_mul_of_nonneg_right hratio hL.le
    have hh' : L ≤ L/a := (le_div_iff₀ ha).mpr (by nlinarith only [ha₁,hL])
    calc
      _ = (r/z)*L+L := by ring
      _ ≤ (1/a)*L+L/a := add_le_add hh hh'
      _ = _ := by ring
  have hs₂ := pow_le_pow_left₀ (show 0 ≤ r*L/z+L by positivity) hs 2
  have hbase := source_group_spectrum_ratio a r z F E c L ha hr hz hF hE hc hL har
  have hm := mul_le_mul hbase hs₂ (sq_nonneg _) (by positivity : 0 ≤ a^3*F*E/(c*L^8))
  calc
    _ = ((a^4*r*E^2/L^8)/(c*z*E/F))*(r*L/z+L)^2 := by ring
    _ ≤ (a^3*F*E/(c*L^8))*(2*L/a)^2 := hm
    _ = _ := by field_simp <;> ring

/-- Simplified inverse-logarithmic budgets follow without any loss
in the small density parameter or the varying rank factor. -/
theorem source_group_logarithmic_budgets (a r z F E c L : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hFL : F ≤ L) (hE : 0 < E) (hE₁ : E ≤ 1) (hc : 0 < c)
    (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)/(c*z*E/F) ≤ 1/(c*L^7) ∧
    (a^4*r*E^2/L^8)*(r*L/z)/z ≤ 1/L^7 ∧
    (a^4*r*E^2/L^8)*(r*L/z+L)^2/(c*z*E/F) ≤ 4/(c*L^5) := by
  have ha₂ : a^2 ≤ 1 := by nlinarith only [ha,ha₁]
  have ha₃ : a^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha₁ 3
  have hE₂ : E^2 ≤ 1 := by nlinarith only [hE,hE₁]
  have hFE : F*E ≤ L := (mul_le_mul_of_nonneg_left hE₁ hF.le).trans (by simpa using hFL)
  have hnum : a^3*F*E ≤ L := by
    have hh := mul_le_mul_of_nonneg_right ha₃ (mul_nonneg hF.le hE.le)
    nlinarith only [hh,hFE]
  have hnum₂ : a^2*E^2 ≤ 1 := by nlinarith only [ha₂,hE₂,sq_nonneg a,sq_nonneg E]
  have hnum₃ : 4*a*F*E ≤ 4*L := by
    have hh := mul_le_mul_of_nonneg_left ha₁ (mul_nonneg hF.le hE.le)
    nlinarith only [hh,hFE]
  refine ⟨(source_group_spectrum_ratio a r z F E c L ha hr hz hF hE hc hL har).trans ?_,
    (source_group_record_ratio a r z E L ha hr hz hE.le hL har).trans ?_,
    (source_group_entropy_ratio a r z F E c L ha ha₁ hr hz hF hE hc hL har).trans ?_⟩
  · calc
      _ ≤ L/(c*L^8) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by field_simp <;> ring
  · exact div_le_div_of_nonneg_right hnum₂ (by positivity)
  · calc
      _ ≤ (4*L)/(c*L^6) := div_le_div_of_nonneg_right hnum₃ (by positivity)
      _ = _ := by field_simp <;> ring
end BinaryAdjacencyRank
