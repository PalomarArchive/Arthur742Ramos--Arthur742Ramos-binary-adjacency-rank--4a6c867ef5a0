module

public import BinaryAdjacencyRank.BalancedSignLemma

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Repeating directions gives a linearly sized balanced family whose
length is also at least the ambient dimension. The frame lower constant
is preserved, supplying the quantitative zonotope radius in Section 4.1. -/
theorem exists_balanced_sign_family_with_size_bounds :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
          c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i| := by
  classical
  obtain ⟨C, c, hC, hc, hfamily⟩ := exists_balanced_sign_family
  refine ⟨C + 1, c, by linarith only [hC], hc, ?_⟩
  intro t ht htpos
  obtain ⟨J, v, hJ, hJsize, hsign, hbalance, hlower⟩ := hfamily t ht htpos
  let q := t / J + 1
  let J' := q * J
  have hlarge : t ≤ J' := by
    have hmod := Nat.mod_lt t hJ
    have hdecomp := Nat.div_add_mod t J
    dsimp [J', q]
    nlinarith only [hmod, hdecomp]
  have hupper : J' ≤ t + J := by
    have hh := Nat.div_mul_le_self t J
    dsimp [J', q]
    nlinarith only [hh]
  have hsize : (J' : ℝ) ≤ (C + 1) * t := by
    have hh : (J' : ℝ) ≤ (t : ℝ) + J := by exact_mod_cast hupper
    nlinarith only [hh, hJsize]
  let e : Fin J' ≃ Fin q × Fin J := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod]
    rfl)
  let V : Fin J' → Fin t → ℝ := fun j => v (e j).2
  refine ⟨J', V, hlarge, hsize, (fun j i => hsign (e j).2 i), (fun j => hbalance (e j).2), ?_⟩
  intro y hy
  have heq : (∑ j : Fin J', |∑ i, V j i * y i|) =
      (q : ℝ) * (∑ j : Fin J, |∑ i, v j i * y i|) := by
    have hh := Equiv.sum_comp e (fun a : Fin q × Fin J => |∑ i, v a.2 i * y i|)
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    exact hh
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left (hlower y hy) (by positivity : (0 : ℝ) ≤ q)
  have hcast : (J' : ℝ) = (q : ℝ) * J := by simp only [J', Nat.cast_mul]
  rw [hcast]
  nlinarith only [hh]

end BinaryAdjacencyRank
