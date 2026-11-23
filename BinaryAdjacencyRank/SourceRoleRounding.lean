module
public import BinaryAdjacencyRank.QuadraticCalibration
public import BinaryAdjacencyRank.UniformCubicSquare
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Taking the positive integer part loses at most a factor two once
the source group-size expression exceeds two. -/
theorem source_group_floor_bounds (x : ℝ) (hx : 2 ≤ x) :
    0 < ⌊x⌋₊ ∧ x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  have hpos := Nat.floor_pos.mpr (show 1 ≤ x by linarith only [hx])
  have hlo := Nat.lt_floor_add_one x
  exact ⟨hpos,by linarith only [hlo,hx],Nat.floor_le (by linarith only [hx])⟩

/-- The literal group-count floor produces more than r ordinary
positions, with loss below one whole group and total at most 2r. -/
theorem source_position_floor_bounds (r : ℝ) (ell : ℕ)
    (hell : 0 < ell) (hsmall : (ell : ℝ) < r) :
    0 < ⌊2*r/(ell : ℝ)⌋₊ ∧
      r < (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ∧
      2*r-(ell : ℝ) < (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ∧
      (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ≤ 2*r ∧
      (⌊2*r/(ell : ℝ)⌋₊ : ℝ) ≤ 2*r/(ell : ℝ) := by
  have he : (0 : ℝ) < ell := by exact_mod_cast hell
  have hr : 0 < r := he.trans hsmall
  have hratio : 2 ≤ 2*r/(ell : ℝ) := (le_div_iff₀ he).mpr (by linarith only [hsmall])
  obtain ⟨hg,_,hgu⟩ := source_group_floor_bounds _ hratio
  have hl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (2*r/(ell : ℝ))) he
  have hu := mul_le_mul_of_nonneg_right hgu he.le
  rw [div_mul_cancel₀ _ he.ne'] at hl hu
  refine ⟨hg,?_,?_,hu,hgu⟩ <;> linarith only [hl,hsmall]

/-- The source even rounding can be chosen positive and remains
between half and twice its unrounded value. -/
theorem exists_source_even_rounding (x : ℝ) (hx : 2 ≤ x) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ |(m : ℝ)-x| ≤ 1 ∧
      x/2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x := by
  obtain ⟨m,hm,herr⟩ := exists_nat_parity_rounding x (by linarith only [hx]) 0
  have hh := abs_le.mp herr
  have hpos : (0 : ℝ) < m := by linarith only [hh.1,hx]
  refine ⟨m,by exact_mod_cast hpos,by simpa using hm,herr,?_,?_⟩ <;>
    linarith only [hh.1,hh.2,hx]

/-- The integer correction budget M=ceil(t log²r) has controlled
rounding loss, uniformly for every real expression at least one. -/
theorem source_correction_ceil_bounds (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2*x := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ x by linarith only [hx])
  exact ⟨Nat.le_ceil _,by linarith only [hh,hx]⟩

/-- All strict small-constant requirements in the manuscript can be
met before the graph, rank factor, or asymptotic threshold is chosen. -/
theorem exists_source_small_constants (τ C : ℝ) (hτ : 0 < τ) (hC : 0 < C) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 := by
  let b := min (1/20000 : ℝ) (τ/12)
  let c := min (1/4 : ℝ) (τ/(16*C))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hb₁ : b ≤ 1/20000 := min_le_left _ _
  have hbτ : b ≤ τ/12 := min_le_right _ _
  have hc₁ : c ≤ 1/4 := min_le_left _ _
  have hcτ : c ≤ τ/(16*C) := min_le_right _ _
  have hcub : c^3 ≤ c := by
    have hs : c^2 ≤ 1 := by nlinarith only [sq_nonneg c,hc₁,hc]
    have hh := mul_le_mul_of_nonneg_right hs hc.le
    nlinarith only [hh]
  have hm := mul_le_mul_of_nonneg_left hcub (show 0 ≤ 16*C by positivity)
  have hτ' := (le_div_iff₀ (show 0 < 16*C by positivity)).mp hcτ
  refine ⟨b,c,hb,by linarith only [hb₁],by linarith only [hbτ],hc,hc₁,?_,?_⟩
  · nlinarith only [hm,hτ']
  · nlinarith only [hcub,hc₁]
end BinaryAdjacencyRank
