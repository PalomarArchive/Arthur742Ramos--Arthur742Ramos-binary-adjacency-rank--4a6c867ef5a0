module
public import BinaryAdjacencyRank.BalancedPanelControllerSets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The binary panel denominations have actual balanced controller sets
and the precise integer load vectors required by even-defect correction. -/
theorem exists_balanced_binary_panel_family (t k m : ℕ) (ht : 0 < t)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (hlo : ∀ j : Fin k, p (Sum.inl j)*q (Sum.inl j) = 2^(j:ℕ))
    (hhi : ∀ j : Fin m, p (Sum.inr j)*q (Sum.inr j) = 2^k) :
    ∃ C : ∀ j : Fin k ⊕ Fin m, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ,
      (∀ j a, (C j (Sum.inl a)).card = q j) ∧
      (∀ j a, (C j (Sum.inr a)).card = p j) ∧
      (∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0) ∧
      (∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ)) ∧
      (∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k) ∧
      ∀ j i, |(ℓ j i : ℝ)-(∑ a, (ℓ j a : ℝ))/t| ≤ 1 := by
  classical
  choose C hCp hCq htotal hbound using fun j => exists_balanced_panel_controller_sets t (p j) (q j) ht (hp j) (hq j)
  let ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ := fun j i =>
    ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0
  have htotal' (j : Fin k ⊕ Fin m) : (∑ i, ℓ j i) = 2*(p j:ℤ)*q j := htotal j
  refine ⟨C,ℓ,hCp,hCq,(fun _ _ => rfl),?_,?_,?_⟩
  · intro j
    rw [htotal']
    have hh : (p (Sum.inl j):ℤ)*q (Sum.inl j) = (2:ℤ)^(j:ℕ) := by exact_mod_cast hlo j
    nlinarith only [hh]
  · intro j
    rw [htotal']
    have hh : (p (Sum.inr j):ℤ)*q (Sum.inr j) = (2:ℤ)^k := by exact_mod_cast hhi j
    nlinarith only [hh]
  · intro j i
    have hs : (∑ a, (ℓ j a : ℝ)) = 2*(p j:ℝ)*q j := by exact_mod_cast htotal' j
    rw [hs]
    simpa only [ℓ,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,Nat.cast_one] using hbound j i
end BinaryAdjacencyRank
