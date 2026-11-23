module
public import BinaryAdjacencyRank.SwapCancellation
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Simultaneous cancellation for a family of swaps whose bad-coordinate
pattern is invariant. Choosing the first bad pair gives one involution and
leaves only the mass on which every pair agrees. -/
theorem character_bound_of_multiple_swaps {Ω J : Type*} [Fintype Ω] [Fintype J]
    [LinearOrder J] (μ χ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (bad : J → Ω → Prop)
    (σ : J → Ω ≃ Ω) (hσ : ∀ j, Function.Involutive (σ j))
    (hμσ : ∀ j x, μ (σ j x) = μ x)
    (hbad : ∀ j k x, bad k (σ j x) ↔ bad k x)
    (hflip : ∀ j x, bad j x → χ (σ j x) = -χ x)
    [DecidablePred (fun x : Ω => ∀ j, ¬bad j x)] :
    |∑ x : Ω, μ x * χ x| ≤ ∑ x : Ω, if ∀ j, ¬bad j x then μ x else 0 := by
  classical
  let B : Ω → Finset J := fun x => Finset.univ.filter (fun j => bad j x)
  have hB (j : J) (x : Ω) : B (σ j x) = B x := by
    ext k
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hbad]
  let τ : Ω → Ω := fun x => if h : (B x).Nonempty then σ ((B x).min' h) x else x
  have hτB (x : Ω) : B (τ x) = B x := by
    dsimp only [τ]
    split_ifs with h
    · exact hB _ x
    · rfl
  have hτ : Function.Involutive τ := by
    intro x
    change (if h : (B (τ x)).Nonempty then σ ((B (τ x)).min' h) (τ x) else τ x) = x
    rw [hτB]
    by_cases hx : (B x).Nonempty
    · rw [dif_pos hx]
      change σ ((B x).min' hx) (if h : (B x).Nonempty then σ ((B x).min' h) x else x) = x
      rw [dif_pos hx]
      exact hσ _ x
    · rw [dif_neg hx]
      change (if h : (B x).Nonempty then σ ((B x).min' h) x else x) = x
      rw [dif_neg hx]
  let e : Ω ≃ Ω := ⟨τ, τ, hτ, hτ⟩
  have hμe (x : Ω) : μ (e x) = μ x := by
    change μ (τ x) = μ x
    dsimp only [τ]
    split_ifs
    · exact hμσ _ x
    · rfl
  have hχe (x : Ω) : χ (e x) = if (B x).Nonempty then -χ x else χ x := by
    change χ (τ x) = _
    dsimp only [τ]
    split_ifs with hx
    · exact hflip _ x (Finset.mem_filter.mp (Finset.min'_mem _ hx)).2
    · rfl
  have hh := character_gap_of_sign_reversing_equiv μ χ hμ hmass hχ
    (fun x => (B x).Nonempty) e hμe hχe
  have hgood (x : Ω) : (∀ j, ¬bad j x) ↔ ¬(B x).Nonempty := by
    constructor
    · intro h ⟨j, hj⟩
      exact h j (Finset.mem_filter.mp hj).2
    · intro h j hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hsum : (∑ x : Ω, if ∀ j, ¬bad j x then μ x else 0) +
      (∑ x : Ω, if (B x).Nonempty then μ x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hmass]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hgood]
    by_cases h : (B x).Nonempty <;> simp [h]
  linarith only [hh, hsum]
end BinaryAdjacencyRank
