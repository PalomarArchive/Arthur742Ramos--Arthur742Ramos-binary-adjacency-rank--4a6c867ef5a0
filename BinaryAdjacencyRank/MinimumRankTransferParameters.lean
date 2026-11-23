module

public import BinaryAdjacencyRank.Corollaries

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Quantitative logarithmic stability under losing at most half the
vertices: the loss in log(z) is at most 2 log(2)/z. -/
theorem half_order_log_stability (z z' : ℝ) (hz : 4 ≤ z)
    (hlower : z - Real.log 2 ≤ z') (hupper : z' ≤ z) :
    1 < z' ∧ z / 2 ≤ z' ∧ Real.log z - Real.log z' ≤ 2 * Real.log 2 / z ∧
      Real.log z ≤ 2 * Real.log z' := by
  have hlog2₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2₁ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hzpos : 0 < z := by linarith only [hz]
  have hz' : 1 < z' := by linarith only [hz, hlower, hlog2₁]
  have hz'pos : 0 < z' := zero_lt_one.trans hz'
  have hhalf : z / 2 ≤ z' := by linarith only [hz, hlower, hlog2₁]
  have hdiff : z - z' ≤ Real.log 2 := by linarith only [hlower]
  have hfrac : (z - z') / z' ≤ 2 * Real.log 2 / z := by
    apply (div_le_div_iff₀ hz'pos hzpos).mpr
    have hh₁ := mul_le_mul_of_nonneg_right hdiff hzpos.le
    have hh₂ := mul_le_mul_of_nonneg_left hhalf hlog2₀.le
    nlinarith only [hh₁, hh₂]
  have hlogdiff : Real.log z - Real.log z' ≤ 2 * Real.log 2 / z := by
    calc
      _ = Real.log (z / z') := (Real.log_div hzpos.ne' hz'pos.ne').symm
      _ ≤ z / z' - 1 := Real.log_le_sub_one_of_pos (div_pos hzpos hz'pos)
      _ = (z - z') / z' := by field_simp
      _ ≤ _ := hfrac
  have hloghalf : Real.log z - Real.log 2 ≤ Real.log z' := by
    rw [← Real.log_div hzpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hhalf
  have hlogz : 2 * Real.log 2 ≤ Real.log z := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hz
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hh
    linarith only [hh]
  exact ⟨hz', hhalf, hlogdiff, by linarith only [hloghalf, hlogz]⟩

/-- The cutoff and strict exponent comparison used in the minimum-rank
transfer, with explicit finite lower bounds instead of an informal O(1/z). -/
theorem minimum_rank_transfer_parameters (z z' b c F F' : ℝ)
    (hz : 4 ≤ z) (hb : 0 < b) (hb₁ : b ≤ 1) (hc : 0 < c)
    (hlog : 16 * Real.log 2 / b < Real.log z)
    (hF : 1 ≤ F) (hFz : F ≤ z) (hF' : 1 ≤ F') (hFF' : F' ≤ 2 * F)
    (hlower : z - Real.log 2 ≤ z') (hupper : z' ≤ z)
    (hcut : F ≤ (c / 4) * (Real.log z) ^ (1 / 3 : ℝ)) :
    F' ≤ c * (Real.log z') ^ (1 / 3 : ℝ) ∧
      z ^ (1 + (b / 4) / F) < z' ^ (1 + b / F') := by
  obtain ⟨hz', _, hlogdiff, hlogratio⟩ := half_order_log_stability z z' hz hlower hupper
  have hzpos : 0 < z := by linarith only [hz]
  have hz'pos : 0 < z' := zero_lt_one.trans hz'
  have hlogz' : 0 < Real.log z' := Real.log_pos hz'
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hF'pos : 0 < F' := zero_lt_one.trans_le hF'
  have hroots : (Real.log z) ^ (1 / 3 : ℝ) ≤ 2 * (Real.log z') ^ (1 / 3 : ℝ) := by
    have hh : Real.log z ≤ 8 * Real.log z' := by linarith only [hlogratio, hlogz']
    have hp := Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hz])) hh
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hlogz'.le] at hp
    have height : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rwa [height] at hp
  refine ⟨?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hroots (show 0 ≤ c / 4 by positivity)
    linarith only [hFF', hcut, hh]
  have hquot : b / F' ≥ b / (2 * F) :=
    div_le_div_of_nonneg_left hb.le hF'pos hFF'
  have hquot₁ : b / (2 * F) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * F)).mpr
    linarith only [hb₁, hF]
  have hloss : (1 + b / (2 * F)) * (Real.log z - Real.log z') ≤ 3 * Real.log 2 / z := by
    calc
      _ ≤ (1 + b / (2 * F)) * (2 * Real.log 2 / z) :=
        mul_le_mul_of_nonneg_left hlogdiff (by positivity)
      _ ≤ (3 / 2 : ℝ) * (2 * Real.log 2 / z) :=
        mul_le_mul_of_nonneg_right (by linarith only [hquot₁]) (by positivity)
      _ = _ := by ring
  have hgain : 4 * Real.log 2 < b / 4 * Real.log z := by
    have hh := (div_lt_iff₀ hb).mp hlog
    nlinarith only [hh]
  have hmargin : 3 * Real.log 2 / z < (b / (4 * F)) * Real.log z := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ < (b / 4 * Real.log z) / z :=
        div_lt_div_of_pos_right (by linarith only [hgain, hlog2]) hzpos
      _ ≤ (b / 4 * Real.log z) / F :=
        div_le_div_of_nonneg_left (by positivity) hFpos hFz
      _ = _ := by field_simp
  have hcomp : (1 + (b / 4) / F) * Real.log z <
      (1 + b / (2 * F)) * Real.log z' := by
    have heq : (b / 4) / F = b / (4 * F) := by ring
    rw [heq]
    have heq₂ : b / (2 * F) = 2 * (b / (4 * F)) := by ring
    rw [heq₂] at hloss ⊢
    nlinarith only [hloss, hmargin]
  rw [Real.rpow_def_of_pos hzpos, Real.rpow_def_of_pos hz'pos]
  apply Real.exp_lt_exp.mpr
  have hh : (1 + b / (2 * F)) * Real.log z' ≤ (1 + b / F') * Real.log z' :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hquot) hlogz'.le
  nlinarith only [hcomp, hh]

end BinaryAdjacencyRank
