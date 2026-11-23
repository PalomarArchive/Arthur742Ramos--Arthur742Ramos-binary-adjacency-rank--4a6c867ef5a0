module
public import BinaryAdjacencyRank.SourceGroupConcentrationBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Including controllers gives at most 3r main positions. The actual
full group degree variance still yields the source O(r sqrt(log r)) error
simultaneously for all groups, with failure at most 1/(2 log r). -/
theorem source_full_group_concentration_budget {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B : J → ℝ)
    (r ell h L σ : ℝ) (hr : 3 ≤ r) (hell : 1 ≤ ell) (hellr : ell ≤ r)
    (hh : 0 ≤ h) (hhr : h ≤ 3*r) (hL : 0 < L) (hσ : 0 ≤ σ) (hσr : σ ≤ 1/r^6)
    (hpositions : ell*(Fintype.card J:ℝ) ≤ 2*r)
    (hmean : ∀ j, |m j| ≤ B j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ 2*ell*h+(ell*h)^2*σ) :
    (∑ x, if ∃ j, B j+9*r*Real.sqrt L ≤ |Z j x| then μ x else 0) ≤ 1/(2*L) := by
  classical
  let R := (3/2:ℝ)*r
  have hrpos : 0 < r := by linarith only [hr]
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hpow : R^4 ≤ r^6 := by
    have hr2 : (9:ℝ) ≤ r^2 := by
      have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hr 2
      norm_num at hh'
      exact hh'
    have hh' := mul_le_mul_of_nonneg_right (show (3/2:ℝ)^4 ≤ r^2 by nlinarith only [hr2]) (pow_nonneg hrpos.le 4)
    dsimp [R]
    nlinarith only [hh']
  have hσR : σ ≤ 1/R^4 := hσr.trans (one_div_le_one_div_of_le (pow_pos hRpos 4) hpow)
  have hbound := source_group_concentration_budget μ hμ Z m B R ell h L σ
    (by dsimp [R]; linarith only [hr]) hell (by dsimp [R]; linarith only [hellr,hr])
    hh (by dsimp [R]; linarith only [hhr]) hL hσ hσR hmean hV
  have hthreshold : 4*Real.sqrt (R*ell*(Fintype.card J:ℝ)*L) ≤ 9*r*Real.sqrt L := by
    have hp : ell*(Fintype.card J:ℝ) ≤ 2*R := by dsimp [R]; linarith only [hpositions,hr]
    have hh' := source_group_deviation_scale_bound R ell (Fintype.card J) L hRpos.le
      (by linarith only [hell]) (Nat.cast_nonneg _) hL.le hp
    convert hh' using 1 <;> dsimp [R] <;> ring
  apply le_trans ?_ hbound
  apply finite_weighted_event_mass_mono μ hμ
  intro x hx
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,by linarith only [hj,hthreshold]⟩
end BinaryAdjacencyRank
