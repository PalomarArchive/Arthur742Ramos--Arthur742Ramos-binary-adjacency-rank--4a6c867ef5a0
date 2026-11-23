module
public import BinaryAdjacencyRank.PhysicalControllerDegreeBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Half-mean error on every nonloop edge gives the literal expected
graph-degree error, with exactly one omitted self-position. -/
theorem finite_graph_degree_mean_error {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (μ : C → ℝ) (G : C → SimpleGraph I) (ε : ℝ)
    (hedge : ∀ a b, a ≠ b →
      |(∑ c, μ c*(if (G c).Adj a b then 1 else 0))-1/2| ≤ ε) (a : I) :
    |(∑ c, μ c*((G c).degree a:ℝ))-((Fintype.card I:ℝ)-1)/2| ≤
      ((Fintype.card I:ℝ)-1)*ε := by
  classical
  let T := Finset.univ.erase a
  let edge := fun c b => if (G c).Adj a b then (1:ℝ) else 0
  have hs (c : C) : (∑ b ∈ T, edge c b)=∑ b, edge c b := by
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro b hb hnot
    have hba : b=a := by
      by_contra hn
      exact hnot (Finset.mem_erase.mpr ⟨hn,hb⟩)
    subst b
    simp [edge]
  have hdegree (c : C) : ((G c).degree a:ℝ)=∑ b ∈ T, edge c b :=
    ((G c).degree_eq_sum_if_adj a).trans (hs c).symm
  have hcount : (T.card:ℝ)=(Fintype.card I:ℝ)-1 := by
    have hh := Finset.card_erase_add_one (s := (Finset.univ : Finset I)) (Finset.mem_univ a)
    have hh' : (T.card:ℝ)+1=Fintype.card I := by simpa only [T,Nat.cast_add,Nat.cast_one,Finset.card_univ] using congrArg (fun n : ℕ => (n:ℝ)) hh
    linarith only [hh']
  have hexpect : (∑ c, μ c*((G c).degree a:ℝ))=∑ b ∈ T, ∑ c, μ c*edge c b := by
    simp_rw [hdegree,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcenter : ((Fintype.card I:ℝ)-1)/2=∑ _b ∈ T, (1/2:ℝ) := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [hcount]
    ring
  rw [hexpect,hcenter,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ T, |(∑ c, μ c*edge c b)-1/2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ T, ε := Finset.sum_le_sum (fun b hb => hedge a b (Ne.symm (Finset.mem_erase.mp hb).1))
    _ = (T.card:ℝ)*ε := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by rw [hcount]
end BinaryAdjacencyRank
