module
public import BinaryAdjacencyRank.PanelTotalCorrection
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An actual high panel has exactly 2pq controller incidences, counted
from its prescribed physical neighbor sets. -/
theorem panel_controller_incidence_total {I : Type*} [Fintype I] [DecidableEq I]
    (p q : ℕ) (C : Fin p ⊕ Fin q → Finset I)
    (hCp : ∀ a, (C (Sum.inl a)).card = q) (hCq : ∀ a, (C (Sum.inr a)).card = p) :
    (∑ i : I, ∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1 : ℤ) else 0) = 2*(p : ℤ)*q := by
  classical
  have hcount (a : Fin p ⊕ Fin q) : (∑ i : I, if i ∈ C a then (1 : ℤ) else 0) = (C a).card := by simp
  rw [Finset.sum_comm,Fintype.sum_sum_type]
  simp only [hcount,hCp,hCq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The complete panel family's baseline controller mean satisfies the
one-sixteenth selected-size bound required by reserve calibration. -/
theorem panel_family_baseline_mean_bound {J : Type*} [Fintype J]
    (t : ℝ) (ht : 0 < t) (p q : J → ℕ)
    (hp : ∀ j, (p j : ℝ) ≤ t/8) (hq : ∀ j, (q j : ℝ) ≤ t/8) :
    0 ≤ (∑ j, 2*(p j : ℝ)*q j)/t ∧
      (∑ j, 2*(p j : ℝ)*q j)/t ≤ (∑ j, 2*((p j : ℝ)+q j))/16 := by
  constructor
  · positivity
  · rw [Finset.sum_div,Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => panel_pair_baseline_mean_bound t (p j) (q j) ht
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hp j) (hq j))
end BinaryAdjacencyRank
