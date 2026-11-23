module

public import BinaryAdjacencyRank.EuclideanPacking

public section
open scoped Classical BigOperators NNReal ENNReal
open Metric Set
namespace BinaryAdjacencyRank

/-- A finite epsilon-net of the unit sphere with the volumetric
(1+2/epsilon)^dimension cardinality bound. The points themselves lie on
the sphere, as needed for the probabilistic estimates. -/
theorem exists_unit_sphere_net {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset E, (∀ x ∈ S, ‖x‖ = 1) ∧
      (S.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε := by
  classical
  let r : ℝ≥0 := ⟨ε, hε.le⟩
  let A := Metric.sphere (0 : E) 1
  have hr : 0 < r := hε
  obtain ⟨C, hCsub, hCfinite, hCcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := r / 2) (by positivity) (isCompact_sphere (0 : E) 1)
  have hhalf : (2 : ℝ≥0) * (r / 2) = r := by
    apply NNReal.coe_injective
    change (2 : ℝ) * (ε / 2) = ε
    ring
  have hpacking : Metric.packingNumber r A ≠ ⊤ := by
    have hh : Metric.packingNumber r A ≤ C.encard := by
      rw [← hhalf]
      exact (Metric.packingNumber_two_mul_le_externalCoveringNumber (r / 2) A).trans
        hCcover.externalCoveringNumber_le_encard
    have hCtop : C.encard < ⊤ := Set.encard_lt_top_iff.mpr hCfinite
    exact (hh.trans_lt hCtop).ne
  let D := Metric.maximalSeparatedSet r A
  have hDsub : D ⊆ A := Metric.maximalSeparatedSet_subset
  have hDfinite : D.Finite := Set.encard_ne_top_iff.mp (by
    dsimp [D]
    rw [Metric.encard_maximalSeparatedSet hpacking]
    exact hpacking)
  have hDsep : Metric.IsSeparated r D := Metric.isSeparated_maximalSeparatedSet
  have hDcover : Metric.IsCover r A D := Metric.isCover_maximalSeparatedSet hpacking
  let S := hDfinite.toFinset
  have hSunit : ∀ x ∈ S, ‖x‖ = 1 := by
    intro x hx
    have hxD : x ∈ D := by simpa only [S, Set.Finite.mem_toFinset] using hx
    have hh := hDsub hxD
    simpa only [A, Metric.mem_sphere, dist_zero_right] using hh
  refine ⟨S, hSunit, ?_, ?_⟩
  · apply unit_ball_separated_card_le S ε hε (fun x hx => (hSunit x hx).le)
    intro x hx y hy hxy
    have hxD : x ∈ D := by simpa only [S, Set.Finite.mem_toFinset] using hx
    have hyD : y ∈ D := by simpa only [S, Set.Finite.mem_toFinset] using hy
    have hh := hDsep hxD hyD hxy
    rw [ENNReal.coe_nnreal_eq, edist_dist] at hh
    have hd : 0 < dist x y := dist_pos.mpr hxy
    exact ((ENNReal.ofReal_lt_ofReal_iff hd).mp hh).le
  · intro x hx
    have hxA : x ∈ A := by simpa only [A, Metric.mem_sphere, dist_zero_right] using hx
    obtain ⟨y, hy, hxy⟩ := hDcover hxA
    refine ⟨y, by simpa only [S, Set.Finite.mem_toFinset] using hy, ?_⟩
    change edist x y ≤ (r : ℝ≥0∞) at hxy
    rw [edist_dist, ENNReal.coe_nnreal_eq] at hxy
    have hh := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hxy
    simpa only [dist_eq_norm] using hh

end BinaryAdjacencyRank
