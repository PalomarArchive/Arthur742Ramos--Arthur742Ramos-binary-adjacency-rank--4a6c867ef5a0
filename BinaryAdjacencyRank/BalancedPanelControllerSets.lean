module
public import BinaryAdjacencyRank.ReserveOrdinaryAllocation
public import BinaryAdjacencyRank.PanelIncidenceTotals
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Each actual panel has controller neighbor sets with the prescribed
side degrees, exact total 2pq, and load error at most one at every controller. -/
theorem exists_balanced_panel_controller_sets (t p q : ℕ) (ht : 0 < t)
    (hp : p ≤ t) (hq : q ≤ t) :
    ∃ C : (Fin p ⊕ Fin q) → Finset (Fin t),
      (∀ a, (C (Sum.inl a)).card = q) ∧ (∀ a, (C (Sum.inr a)).card = p) ∧
      (∑ i : Fin t, ∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1:ℤ) else 0) = 2*(p:ℤ)*q ∧
      ∀ i : Fin t,
        |((∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1:ℤ) else 0) : ℝ)-(2*(p:ℝ)*q)/t| ≤ 1 := by
  classical
  let d : Fin p ⊕ Fin q → ℕ := Sum.elim (fun _ => q) (fun _ => p)
  obtain ⟨C,hC,hcols⟩ := exists_balanced_reserve_ordinary_sets t ht d (by
    rintro (a|a)
    · exact hq
    · exact hp)
  have hCp (a : Fin p) : (C (Sum.inl a)).card = q := hC (Sum.inl a)
  have hCq (a : Fin q) : (C (Sum.inr a)).card = p := hC (Sum.inr a)
  have hsum : (∑ a : Fin p ⊕ Fin q, (d a : ℝ)) = 2*(p:ℝ)*q := by
    simp only [d,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  refine ⟨C,hCp,hCq,panel_controller_incidence_total p q C hCp hCq,?_⟩
  intro i
  have hh := hcols i
  rw [hsum] at hh
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero] using hh
end BinaryAdjacencyRank
