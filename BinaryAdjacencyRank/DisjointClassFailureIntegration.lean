module
public import BinaryAdjacencyRank.ConditionalFibreFailure
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Average uniform conditional failure estimates over disjoint classes,
including dependent trace refinements, without a bound on their number.
Only the uncovered mass and common conditional failure cost are charged. -/
theorem disjoint_class_failure_mass_bound {Ω K : Type*}
    [Fintype Ω] [Fintype K]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x=1)
    (A : K → Finset Ω) (hA : Pairwise (fun k l => Disjoint (A k) (A l)))
    (bad : Ω → Prop) (δ ε : ℝ) (hε : 0 ≤ ε)
    (houtside : (∑ x, if x ∉ Finset.univ.biUnion A then μ x else 0) ≤ δ)
    (hclass : ∀ k, (∑ x ∈ A k, if bad x then μ x else 0) ≤ ε*(∑ x ∈ A k, μ x)) :
    (∑ x, if bad x then μ x else 0) ≤ δ+ε := by
  classical
  let U := Finset.univ.biUnion A
  have hdisj : ((Finset.univ:Finset K):Set K).PairwiseDisjoint A := fun k _ l _ hkl => hA hkl
  have hU : (∑ x ∈ U, μ x) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hμ x)).trans hmass.le
  have hinside : (∑ x ∈ U, if bad x then μ x else 0) ≤ ε := by
    rw [show U=Finset.univ.biUnion A from rfl,Finset.sum_biUnion hdisj]
    calc
      _ ≤ ∑ k, ε*(∑ x ∈ A k, μ x) := Finset.sum_le_sum (fun k _ => hclass k)
      _ = ε*(∑ x ∈ U, μ x) := by rw [← Finset.mul_sum,Finset.sum_biUnion hdisj]
      _ ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hU hε]
  have hinside' : (∑ x, if x ∈ U ∧ bad x then μ x else 0) ≤ ε := by
    have hpoint (x : Ω) : (if x ∈ U ∧ bad x then μ x else 0) =
        if x ∈ U then (if bad x then μ x else 0) else 0 := by
      by_cases hx : x ∈ U <;> by_cases hb : bad x <;> simp only [hx,hb,and_self,ite_true,ite_false,and_false,false_and]
    simp_rw [hpoint]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact hinside
  have hpoint (x : Ω) : (if bad x then μ x else 0) ≤
      (if x ∉ U then μ x else 0)+(if x ∈ U ∧ bad x then μ x else 0) := by
    by_cases hx : x ∈ U <;> by_cases hb : bad x <;> simp [hx,hb,hμ x]
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ:Finset Ω)) => hpoint x)
  rw [Finset.sum_add_distrib] at hh
  change (∑ x, if x ∉ U then μ x else 0) ≤ δ at houtside
  linarith only [hh,houtside,hinside']
end BinaryAdjacencyRank
