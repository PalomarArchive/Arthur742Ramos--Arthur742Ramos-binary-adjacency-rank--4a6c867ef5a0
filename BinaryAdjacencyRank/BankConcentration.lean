module

public import BinaryAdjacencyRank.StatementDefinitions
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Pi

public section
open scoped Classical BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace BinaryAdjacencyRank

/-- The two-sided Chernoff bound, retaining the concrete sub-Gaussian
normalization used for independent bank assignments. -/
theorem subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (c : ℝ≥0) (hY : HasSubgaussianMGF Y c μ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) := by
  have heq : {ω | ε ≤ |Y ω|} = {ω | ε ≤ Y ω} ∪ {ω | ε ≤ -Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  have hpos := hY.measure_ge_le hε
  have hneg := hY.neg.measure_ge_le hε
  rw [heq]
  have hh := measureReal_union_le (μ := μ) {ω | ε ≤ Y ω} {ω | ε ≤ -Y ω}
  have hneg' : μ.real {ω | ε ≤ -Y ω} ≤ Real.exp (-ε ^ 2 / (2 * c)) := hneg
  linarith

/-- A finite union bound gives one simultaneous good outcome once the sum
of its failure bounds is below one. No measurability of the bad sets is
needed for this outer-measure argument. -/
theorem exists_simultaneous_good {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : I → Set Ω) (b : I → ℝ)
    (hbad : ∀ i, μ.real (bad i) ≤ b i) (hsmall : ∑ i, b i < 1) :
    ∃ ω : Ω, ∀ i, ω ∉ bad i := by
  have hbound : μ.real (⋃ i, bad i) < 1 :=
    (measureReal_iUnion_fintype_le bad).trans_lt
      ((Finset.sum_le_sum (fun i _ => hbad i)).trans_lt hsmall)
  have hnot : (⋃ i, bad i) ≠ Set.univ := by
    intro h
    rw [h, probReal_univ] at hbound
    exact (lt_irrefl (1 : ℝ)) hbound
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hnot
  exact ⟨ω, fun i hi => hω (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- Hoeffding concentration for a finite sum of independent real variables
in [-1,1], with its mean stated as an explicit sum of expectations. -/
theorem independent_bounded_sum_abs_tail {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : V → Ω → ℝ) (X : Finset V)
    (hindep : iIndepFun Z μ)
    (hbound : ∀ v ∈ X, ∀ᵐ ω ∂μ, Z v ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmeas : ∀ v ∈ X, AEMeasurable (Z v) μ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ v ∈ X, Z v ω) - ∑ v ∈ X, ∫ ω, Z v ω ∂μ|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * X.card)) := by
  have hSG (v : V) (hv : v ∈ X) :
      HasSubgaussianMGF (fun ω => Z v ω - ∫ ω, Z v ω ∂μ) 1 μ := by
    have hh := hasSubgaussianMGF_of_mem_Icc (hmeas v hv) (hbound v hv)
    norm_num at hh
    exact hh
  have hindep' : iIndepFun (fun v ω => Z v ω - ∫ ω, Z v ω ∂μ) μ :=
    by
      simpa only [Function.comp_def] using
        hindep.comp (fun v x => x - ∫ ω, Z v ω ∂μ) (fun _ => measurable_id.sub_const _)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep' hSG
  have hh := subgaussian_abs_tail μ _ (∑ _ ∈ X, (1 : ℝ≥0)) hsum ε hε
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast] using hh

end BinaryAdjacencyRank
