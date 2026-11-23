module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite sum ignores zero-mass candidates, without requiring any
property of the data assigned to those candidates. -/
theorem sum_positive_support_eq {C : Type*} [Fintype C]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (f : C → ℝ)
    (hf : ∀ c, ν c = 0 → f c = 0) :
    (∑ c : {c : C // 0 < ν c}, f c.val) = ∑ c : C, f c := by
  classical
  have he := Fintype.sum_subtype_add_sum_subtype (fun c => 0 < ν c) f
  have hz : (∑ c : {c : C // ¬0 < ν c}, f c.val) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    exact hf c.val (le_antisymm (le_of_not_gt c.property) (hν _))
  rw [hz,add_zero] at he
  exact he

/-- The independent pair average is unchanged when each candidate is
restricted to positive mass, including arbitrary exceptional factors. -/
theorem double_sum_positive_support_eq {C : Type*} [Fintype C]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (f : C → C → ℝ)
    (hleft : ∀ c c', ν c = 0 → f c c' = 0)
    (hright : ∀ c c', ν c' = 0 → f c c' = 0) :
    (∑ c : {c : C // 0 < ν c}, ∑ c' : {c : C // 0 < ν c}, f c.val c'.val) =
      ∑ c : C, ∑ c' : C, f c c' := by
  classical
  calc
    _ = ∑ c : {c : C // 0 < ν c}, ∑ c' : C, f c.val c' := by
      apply Finset.sum_congr rfl
      intro c _
      exact sum_positive_support_eq ν hν (f c.val) (fun c' hc' => hright c.val c' hc')
    _ = _ := by
      apply sum_positive_support_eq ν hν (fun c => ∑ c' : C, f c c')
      intro c hc
      simp only [hleft c _ hc,Finset.sum_const_zero]
end BinaryAdjacencyRank
