module
public import BinaryAdjacencyRank.MultipleSwapCancellation
public import BinaryAdjacencyRank.FiniteIndependentHoeffding
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Swapping one of several disjoint pairs preserves the full pattern of
which pairs disagree. -/
theorem disjoint_pair_swap_preserves_disagreement {I J : Type*}
    [DecidableEq I] (p : J × Bool ↪ I) (j k : J) (x : I → ZMod 2) :
    x (Equiv.swap (p (j,false)) (p (j,true)) (p (k,false))) ≠
      x (Equiv.swap (p (j,false)) (p (j,true)) (p (k,true))) ↔
    x (p (k,false)) ≠ x (p (k,true)) := by
  classical
  by_cases h : k = j
  · subst k
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ne_comm
  · have hne (a b : Bool) : p (k,a) ≠ p (j,b) := by
      intro he
      exact h (congrArg Prod.fst (p.injective he))
    rw [Equiv.swap_apply_of_ne_of_ne (hne false false) (hne false true),
      Equiv.swap_apply_of_ne_of_ne (hne true false) (hne true true)]

/-- Under an independent identical bit law, the signed weight-k numerator
is supported after cancellation on words equal on every disjoint cross-mask
pair. This is the numerator step in the exponential sphere estimate. -/
theorem paired_weight_sphere_numerator_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
    (p : J × Bool ↪ I) (v : I → ZMod 2)
    (hv : ∀ j, v (p (j,false)) = 1 ∧ v (p (j,true)) = 0)
    (μ : ZMod 2 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμmass : ∑ a, μ a = 1) (k : ℕ) :
    |∑ x : I → ZMod 2, (∏ l, μ (x l)) *
      (if (∑ l : I, if x l = 1 then (1 : ℕ) else 0) = k then binarySign (∑ l, v l * x l) else 0)| ≤
      ∑ x : I → ZMod 2, if ∀ j, x (p (j,false)) = x (p (j,true)) then ∏ l, μ (x l) else 0 := by
  classical
  let w : (I → ZMod 2) → ℝ := fun x => ∏ l, μ (x l)
  let χ : (I → ZMod 2) → ℝ := fun x =>
    if (∑ l : I, if x l = 1 then (1 : ℕ) else 0) = k then binarySign (∑ l, v l * x l) else 0
  let τ : J → Equiv.Perm I := fun j => Equiv.swap (p (j,false)) (p (j,true))
  let σ : J → Equiv.Perm (I → ZMod 2) := fun j => Equiv.arrowCongr (τ j) (Equiv.refl _)
  let bad : J → (I → ZMod 2) → Prop := fun j x => x (p (j,false)) ≠ x (p (j,true))
  have hσapply (j : J) (x : I → ZMod 2) (l : I) : σ j x l = x (τ j l) := rfl
  have hσinv (j : J) : Function.Involutive (σ j) := by
    intro x
    funext l
    simp only [hσapply, τ, Equiv.swap_apply_self]
  have hwmass : ∑ x : I → ZMod 2, w x = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum]
    simp only [hμmass, Finset.prod_const_one]
  have hwinv (j : J) (x : I → ZMod 2) : w (σ j x) = w x := by
    change (∏ l : I, μ (x (τ j l))) = ∏ l : I, μ (x l)
    exact Equiv.prod_comp (τ j) (fun l => μ (x l))
  have hbad (j j' : J) (x : I → ZMod 2) : bad j' (σ j x) ↔ bad j' x := by
    simp only [bad, hσapply, τ]
    exact disjoint_pair_swap_preserves_disagreement p j j' x
  have hflip (j : J) (x : I → ZMod 2) (hx : bad j x) : χ (σ j x) = -χ x := by
    have hweight : (∑ l : I, if (σ j x) l = 1 then (1 : ℕ) else 0) =
        ∑ l : I, if x l = 1 then (1 : ℕ) else 0 := by
      simp only [hσapply]
      exact Equiv.sum_comp (τ j) (fun l => if x l = 1 then (1 : ℕ) else 0)
    have hpair : p (j,false) ≠ p (j,true) := by
      intro h
      have hh := congrArg Prod.snd (p.injective h)
      exact Bool.false_ne_true hh
    dsimp only [χ]
    rw [hweight]
    split_ifs
    · have hh := binary_mask_swap_sign v x (p (j,false)) (p (j,true)) hpair (hv j).1 (hv j).2
      rw [if_pos hx] at hh
      exact hh
    · exact neg_zero.symm
  have hh := character_bound_of_multiple_swaps w χ
    (fun x => Finset.prod_nonneg (fun l _ => hμ (x l))) hwmass (by
      intro x
      dsimp only [χ]
      split_ifs
      · exact (binarySign_abs _).le
      · norm_num) bad σ hσinv hwinv hbad hflip
  simpa only [bad, not_not] using hh
end BinaryAdjacencyRank
