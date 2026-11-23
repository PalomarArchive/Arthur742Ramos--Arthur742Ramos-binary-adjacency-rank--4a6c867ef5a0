module
public import BinaryAdjacencyRank.TerminalPhysicalSupport
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Deleting zero-weight members preserves every weighted statistic. -/
theorem terminal_positive_restriction_sum {Ω : Type*} [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (f : Ω → ℝ) :
    (∑ x ∈ T.filter (fun x => 0 < w x), w x*f x) = ∑ x ∈ T, w x*f x := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  have hn : ¬0 < w x := by simpa only [Finset.mem_filter,hx,true_and] using hnot
  rw [le_antisymm (le_of_not_gt hn) (hw x),zero_mul]

/-- Terminal normalization is unchanged by deleting zero-weight tuples. -/
theorem terminal_positive_restriction_law {Ω : Type*} [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (x : Ω) :
    (if x ∈ T.filter (fun x => 0 < w x) then
      w x/(∑ y ∈ T.filter (fun y => 0 < w y), w y) else 0) =
    (if x ∈ T then w x/(∑ y ∈ T, w y) else 0) := by
  classical
  have he := terminal_positive_restriction_sum w hw T (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  by_cases hx : x ∈ T
  · by_cases hp : 0 < w x
    · simp only [Finset.mem_filter,hx,hp,and_self,if_true]
    · have hz := le_antisymm (le_of_not_gt hp) (hw x)
      simp [hz]
  · simp only [Finset.mem_filter,hx,false_and,if_false]

/-- A terminal atom bound survives support restriction with the same mass. -/
theorem terminal_positive_restriction_atom {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (f : Ω → A) (a : A) :
    (∑ x ∈ T.filter (fun x => 0 < w x), if f x=a then w x else 0) =
      ∑ x ∈ T, if f x=a then w x else 0 := by
  classical
  simpa only [mul_ite,mul_one,mul_zero] using
    terminal_positive_restriction_sum w hw T (fun x => if f x=a then 1 else 0)

/-- Every member of the supported product class belongs to all its physical banks. -/
theorem terminal_positive_restriction_coordinates (m : ℕ) {Ω : Type*} [Fintype Ω]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (T : Finset (Fin m → Ω)) (ω : Fin m → Ω)
    (hω : ω ∈ T.filter (fun ω => 0 < ∏ j, μ j (ω j))) :
    ω ∈ T ∧ ∀ j, 0 < μ j (ω j) := by
  classical
  obtain ⟨hmem,hprod⟩ := Finset.mem_filter.mp hω
  refine ⟨hmem,?_⟩
  intro j
  apply lt_of_le_of_ne (hμ j (ω j))
  intro he
  have hz : (∏ k, μ k (ω k)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) he.symm
  rw [hz] at hprod
  exact (lt_irrefl 0) hprod
end BinaryAdjacencyRank
