module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Tactic

public section
open scoped Classical BigOperators ENNReal NNReal Pointwise Topology
open MeasureTheory Metric Set
namespace BinaryAdjacencyRank

/-- The volumetric packing bound for the unit ball in any finite-dimensional
real normed space. No coordinate grid or dimension-dependent extra factor
is introduced in the net size. -/
theorem unit_ball_separated_card_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Finset E) (ε : ℝ) (hε : 0 < ε)
    (hunit : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ := ε / 2
  let ρ := 1 + ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let A := ⋃ x ∈ S, ball (x : E) δ
  have hd : Set.PairwiseDisjoint (S : Set E) (fun x => ball (x : E) δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have hh := hsep x hx y hy hxy
    dsimp [δ]
    linarith only [hh]
  have hsub : A ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    have hh := hunit x hx
    rw [dist_zero_right]
    dsimp [δ, ρ]
    linarith only [hh]
  have hvolume : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ A := by
        rw [show A = ⋃ x ∈ S, ball (x : E) δ from rfl,
          measure_biUnion_finset hd (fun x _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).mp hvolume
  have hreal : (S.card : ℝ) * δ ^ Module.finrank ℝ E ≤ ρ ^ Module.finrank ℝ E := by
    have hh := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hcancel
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using hh
  calc
    _ ≤ ρ ^ Module.finrank ℝ E / δ ^ Module.finrank ℝ E :=
      (le_div_iff₀ (pow_pos hδ _)).mpr hreal
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [ρ, δ]
      field_simp
      ring

end BinaryAdjacencyRank
