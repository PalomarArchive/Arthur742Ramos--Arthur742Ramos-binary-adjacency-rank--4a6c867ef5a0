module

public import BinaryAdjacencyRank.IIDEmpiricalBounds
public import BinaryAdjacencyRank.FiniteWeightedChoice

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A single physical iid sample has a lower absolute mean and upper
squared mean simultaneously on any finite family, under an explicit
exponential union budget. This is the stochastic part of the net argument. -/
theorem exists_empirical_sample_on_finite_family {Ω K : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (Y : K → Ω → ℝ) (S : Finset K)
    (hsmall : ∀ k ∈ S, (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ Y k x ^ 2 then μ x else 0)
    (hmgf : ∀ k ∈ S, ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * Y k x)) ≤ Real.exp (t ^ 2))
    (N : ℕ) (hbudget : (S.card : ℝ) * (2 * Real.exp (-(N : ℝ) / 192)) < 1) :
    ∃ ω : Fin N → Ω, ∀ k ∈ S,
      (N : ℝ) / 384 < ∑ i, |Y k (ω i)| ∧
      (∑ i, Y k (ω i) ^ 2) < (16 * (Real.log (3 * Real.exp 1) + 1)) * N := by
  let ν : (Fin N → Ω) → ℝ := fun ω => ∏ i, μ (ω i)
  let bad : K → Finset (Fin N → Ω) := fun k => Finset.univ.filter (fun ω =>
    (∑ i, |Y k (ω i)|) ≤ (N : ℝ) / 384 ∨
      (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, Y k (ω i) ^ 2)
  have hν : ∀ ω, 0 ≤ ν ω := fun ω => Finset.prod_nonneg (fun i _ => hμ (ω i))
  have hνmass : (∑ ω, ν ω) = 1 := finite_iid_mass μ hmass N
  have hbad (k : K) (hk : k ∈ S) : (∑ ω ∈ bad k, ν ω) ≤ 2 * Real.exp (-(N : ℝ) / 192) := by
    have hlower := finite_iid_absolute_mean_lower_tail μ (Y k) hμ hmass (hsmall k hk) N
    have hupper := finite_iid_square_mean_upper_tail μ (Y k) hμ hmass (hmgf k hk) N
    have hpoint (ω : Fin N → Ω) :
        (if (∑ i, |Y k (ω i)|) ≤ (N : ℝ) / 384 ∨
          (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, Y k (ω i) ^ 2 then ν ω else 0) ≤
        (if (∑ i, |Y k (ω i)|) ≤ (N : ℝ) / 384 then ν ω else 0) +
          (if (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, Y k (ω i) ^ 2 then ν ω else 0) := by
      have hh := hν ω
      split_ifs <;> simp_all <;> linarith only [hh]
    have hh := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset (Fin N → Ω))) => hpoint ω)
    rw [Finset.sum_add_distrib] at hh
    have hevent : (∑ ω ∈ bad k, ν ω) =
        ∑ ω : Fin N → Ω, if (∑ i, |Y k (ω i)|) ≤ (N : ℝ) / 384 ∨
          (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, Y k (ω i) ^ 2 then ν ω else 0 := by
      rw [← Finset.sum_filter]
    rw [← hevent] at hh
    have hexp : Real.exp (-(N : ℝ)) ≤ Real.exp (-(N : ℝ) / 192) := by
      apply Real.exp_le_exp.mpr
      have hN : (0 : ℝ) ≤ N := by positivity
      linarith only [hN]
    change (∑ ω, if (∑ i, |Y k (ω i)|) ≤ (N : ℝ) / 384 then ν ω else 0) ≤ _ at hlower
    change (∑ ω, if (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, Y k (ω i) ^ 2 then ν ω else 0) ≤ _ at hupper
    linarith only [hh, hlower, hupper, hexp]
  obtain ⟨ω, hω⟩ := exists_finite_weighted_simultaneous_good ν hν hνmass S bad
    (fun _ => 2 * Real.exp (-(N : ℝ) / 192)) hbad
    (by simpa only [Finset.sum_const, nsmul_eq_mul] using hbudget)
  refine ⟨ω, ?_⟩
  intro k hk
  have hh := hω k hk
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hh
  exact ⟨lt_of_not_ge hh.1, lt_of_not_ge hh.2⟩

end BinaryAdjacencyRank
