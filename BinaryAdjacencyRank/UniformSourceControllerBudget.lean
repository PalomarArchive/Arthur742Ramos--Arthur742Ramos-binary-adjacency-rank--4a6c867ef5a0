module
public import BinaryAdjacencyRank.UniformSourceSlicingBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Every term in the source controller error is negligible relative
to its correction budget, including the group-defect change divided over
surviving packet columns. The packet rounding is the literal source choice. -/
theorem eventually_source_controller_error_budget (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ m t M width Δ : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 → m ≤ t → t*(Real.log r)^2 ≤ M →
      m/2 ≤ width → |Δ| ≤ C*r*Real.sqrt (Real.log r) →
      t+Real.log r+M/t+C*Real.sqrt (r*Real.log r)+|Δ|/width+1 ≤ ε*M := by
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_source_packet_degree_error_budget (5*C) δ (by positivity) hδ,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (1/δ))),
    eventually_ge_atTop (4:ℝ)] with r hpacket hL hr
  intro m t M width Δ hm hmt htM hwidth hΔ
  have hL₂ : 2 ≤ Real.log r := (le_max_left _ _).trans hL
  have hLδ : 1/δ ≤ Real.log r := (le_max_right _ _).trans hL
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hroot := Real.sqrt_nonneg r
  have hroot₂ : 2 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hr₀).mpr (by norm_num; exact hr)
  have hrootSq := Real.sq_sqrt hr₀
  have hL₀ : 0 ≤ Real.log r := by linarith only [hL₂]
  have hL₁ : 1 ≤ Real.log r := by linarith only [hL₂]
  have hL₆ : 1 ≤ (Real.log r)^6 := one_le_pow₀ hL₁
  have hLL₆ : Real.log r ≤ (Real.log r)^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ 6 by decide)
  have hA₂ : 2 ≤ Real.sqrt r*(Real.log r)^6 := by
    nlinarith only [mul_le_mul_of_nonneg_left hL₆ hroot,hroot₂]
  have hmlower : Real.sqrt r*(Real.log r)^6/2 ≤ m := by
    have hh := (abs_le.mp hm).1
    linarith only [hh,hA₂]
  have hmroot : Real.sqrt r/2 ≤ m := by
    have hh := mul_le_mul_of_nonneg_left hL₆ hroot
    nlinarith only [hh,hmlower]
  have hmL : Real.log r ≤ m := by
    have hh := mul_le_mul_of_nonneg_right hroot₂ (pow_nonneg hL₀ 6)
    have hround := (abs_le.mp hm).1
    nlinarith only [hh,hround,hLL₆,hL₂]
  have htpos : 0 < t := by linarith only [hmL,hmt,hL₂]
  have hwidthpos : 0 < width := by linarith only [hwidth,hmroot,hroot₂]
  have hLsq : 1 ≤ (Real.log r)^2 := one_le_pow₀ hL₁
  have hLLsq : Real.log r ≤ (Real.log r)^2 := by nlinarith only [hL₂]
  have htM' : t ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hLsq htpos.le
    nlinarith only [hh,htM]
  have hMpos : 0 < M := htpos.trans_le htM'
  have hδL : 1 ≤ δ*Real.log r := by
    have hh := (div_le_iff₀ hδ).mp hLδ
    nlinarith only [hh]
  have hδLsq : 1 ≤ δ*(Real.log r)^2 := by
    have hh := mul_le_mul_of_nonneg_left hLLsq hδ.le
    linarith only [hδL,hh]
  have htδ : t ≤ δ*M := by
    have hh := mul_le_mul_of_nonneg_left hδLsq htpos.le
    have hh' := mul_le_mul_of_nonneg_left htM hδ.le
    nlinarith only [hh,hh']
  have hMdiv : M/t ≤ δ*M := by
    apply (div_le_iff₀ htpos).mpr
    have hh : 1 ≤ δ*t := by nlinarith only [mul_le_mul_of_nonneg_left (hmL.trans hmt) hδ.le,hδL]
    have hh' := mul_le_mul_of_nonneg_left hh hMpos.le
    nlinarith only [hh']
  have hΔratio : |Δ|/width ≤ 4*C*Real.sqrt (r*Real.log r) := by
    apply (div_le_iff₀ hwidthpos).mpr
    rw [Real.sqrt_mul hr₀]
    have hh := mul_le_mul_of_nonneg_left (show Real.sqrt r/4 ≤ width by linarith only [hwidth,hmroot])
      (show 0 ≤ 4*C*(Real.sqrt r*Real.sqrt (Real.log r)) by positivity)
    have he : (4*C*(Real.sqrt r*Real.sqrt (Real.log r)))*(Real.sqrt r/4) = C*r*Real.sqrt (Real.log r) := by
      calc
        _ = C*Real.sqrt (Real.log r)*(Real.sqrt r)^2 := by ring
        _ = _ := by rw [hrootSq]; ring
    rw [he] at hh
    nlinarith only [hΔ,hh]
  have hpack := hpacket m hm
  have hmain : C*Real.sqrt (r*Real.log r)+|Δ|/width ≤ δ*M := by
    have hh := mul_le_mul_of_nonneg_left (hmt.trans htM') hδ.le
    nlinarith only [hpack,hΔratio,hh]
  have hlogδ : Real.log r ≤ δ*M := (hmL.trans hmt).trans htδ
  have honeδ : (1:ℝ) ≤ δ*M := (by linarith only [hL₂] : 1 ≤ Real.log r).trans hlogδ
  dsimp [δ] at htδ hMdiv hmain hlogδ honeδ
  linarith only [htδ,hMdiv,hmain,hlogδ,honeδ]
end BinaryAdjacencyRank
