module
public import BinaryAdjacencyRank.CyclicRows
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The high choice of a p-by-q panel has the required individual
controller degrees and column loads within one of its mean 2pq/t. -/
theorem exists_balanced_panel_neighborhoods (t p q : ℕ) (ht : 0 < t)
    (hp : p ≤ t) (hq : q ≤ t) :
    ∃ C : Fin p ⊕ Fin q → Finset (Fin t),
      (∀ i : Fin p, (C (Sum.inl i)).card = q) ∧
      (∀ i : Fin q, (C (Sum.inr i)).card = p) ∧
      ∀ c : Fin t,
        abs ((∑ s : Fin p ⊕ Fin q, if c ∈ C s then (1 : ℕ) else 0 : ℕ) -
          (2 * (p : ℝ) * q) / t) ≤ 1 := by
  classical
  let e : (Fin p ⊕ Fin q) ≃ Fin (p + q) := finSumFinEquiv
  let d : Fin p ⊕ Fin q → ℕ := Sum.elim (fun _ => q) (fun _ => p)
  obtain ⟨R, hR, hload⟩ := exists_balanced_row_sets t (p + q) ht (fun i => d (e.symm i))
    (by intro i; rcases e.symm i with i | i; exact hq; exact hp)
  refine ⟨fun s => R (e s), ?_, ?_, ?_⟩
  · intro i
    simpa only [e.symm_apply_apply, d, Sum.elim_inl, Sum.elim_inr] using hR (e (Sum.inl i))
  · intro i
    simpa only [e.symm_apply_apply, d, Sum.elim_inl, Sum.elim_inr] using hR (e (Sum.inr i))
  · intro c
    have hcount : (∑ s : Fin p ⊕ Fin q, if c ∈ R (e s) then (1 : ℕ) else 0) =
        ∑ i : Fin (p + q), if c ∈ R i then (1 : ℕ) else 0 :=
      e.sum_comp (fun i => if c ∈ R i then (1 : ℕ) else 0)
    have hsum : (∑ i : Fin (p + q), (d (e.symm i) : ℝ)) = 2 * (p : ℝ) * q := by
      rw [← e.sum_comp (fun i => (d (e.symm i) : ℝ))]
      simp only [e.symm_apply_apply, Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hcount]
    simpa only [hsum] using hload c
end BinaryAdjacencyRank
