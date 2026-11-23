module
public import BinaryAdjacencyRank.CyclicRows
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- All reserve positions can receive their required ordinary neighbor
counts in one allocation, with every ordinary load within one of the mean. -/
theorem exists_balanced_reserve_ordinary_sets {P : Type*} [Fintype P]
    (h : ℕ) (hh : 0 < h) (d : P → ℕ) (hd : ∀ p, d p ≤ h) :
    ∃ R : P → Finset (Fin h), (∀ p, (R p).card = d p) ∧ ∀ o : Fin h,
      |((∑ p : P, if o ∈ R p then (1 : ℕ) else 0) : ℝ)-
        (∑ p : P, (d p : ℝ))/h| ≤ 1 := by
  classical
  let e := Fintype.equivFin P
  obtain ⟨R,hR,hcols⟩ := exists_balanced_row_sets h (Fintype.card P) hh (fun j => d (e.symm j))
    (fun j => hd (e.symm j))
  refine ⟨fun p => R (e p),?_,?_⟩
  · intro p
    simpa only [e.symm_apply_apply] using hR (e p)
  · intro o
    have hload := e.sum_comp (fun j => if o ∈ R j then (1 : ℝ) else 0)
    have hsum := e.symm.sum_comp (fun p => (d p : ℝ))
    simp only [Nat.cast_one]
    rw [hload,← hsum]
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hcols o
end BinaryAdjacencyRank
