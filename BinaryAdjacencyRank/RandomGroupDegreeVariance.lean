module
public import BinaryAdjacencyRank.FiniteCenteredMoments
public import BinaryAdjacencyRank.DirectedEdgeDuplicates
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual degree sum of a group has variance O(|S||I|), plus the
explicit aggregate covariance error. Both orientations of the same edge
are counted among the at most two unavoidable correlated copies. -/
theorem finite_random_group_degree_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (G : Ω → SimpleGraph I) (S : Finset I) (edge : (S × I) → Ω → ℝ)
    (hedge : ∀ e x, edge e x = if (G x).Adj e.1.val e.2 then 1 else 0)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hcov : ∀ e f : S × I,
      ¬((f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val)) →
      |(∑ x, μ x*edge e x*edge f x)-(∑ x, μ x*edge e x)*(∑ x, μ x*edge f x)| ≤ σ) :
    (∑ x, μ x*((∑ i ∈ S, ((G x).degree i : ℝ))-
      (∑ y, μ y*(∑ i ∈ S, ((G y).degree i : ℝ))))^2) ≤
        2*(S.card : ℝ)*Fintype.card I+((S.card : ℝ)*Fintype.card I)^2*σ := by
  classical
  let R : (S × I) → (S × I) → Prop := fun e f =>
    (f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val)
  have hX (e : S × I) (x : Ω) : 0 ≤ edge e x ∧ edge e x ≤ 1 := by
    rw [hedge]
    split_ifs <;> norm_num
  have hsum (x : Ω) : (∑ e : S × I, edge e x) = ∑ i ∈ S, ((G x).degree i : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : S, ((G x).degree i.val : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hedge]
        exact ((G x).degree_eq_sum_if_adj (R := ℝ) i.val).symm
      _ = _ := Finset.sum_coe_sort S (fun i => ((G x).degree i : ℝ))
  have hcenter (x : Ω) : (∑ e : S × I, (edge e x-(∑ y, μ y*edge e y))) =
      (∑ i ∈ S, ((G x).degree i : ℝ))-(∑ y, μ y*(∑ i ∈ S, ((G y).degree i : ℝ))) := by
    rw [Finset.sum_sub_distrib,hsum,Finset.sum_comm]
    simp only [← Finset.mul_sum,hsum]
  have hh := finite_unit_sum_variance_sparse_bound μ hμ hmass (fun _ : S × I => (1 : ℝ)) edge hX R 2
    (directed_group_edge_duplicate_count S) 1 σ (by norm_num) hσ (fun _ => by norm_num) hcov
  simp only [one_mul,one_pow,hcenter,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat] at hh
  nlinarith only [hh]
end BinaryAdjacencyRank
