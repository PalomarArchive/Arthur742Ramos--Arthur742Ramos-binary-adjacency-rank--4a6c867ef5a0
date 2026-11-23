module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A measure-preserving relabeling that reverses a character on a bad
set cancels that set's contribution, giving a gap equal to its mass. -/
theorem character_gap_of_sign_reversing_equiv {Ω : Type*} [Fintype Ω]
    (μ χ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (bad : Ω → Prop) [DecidablePred bad] (σ : Ω ≃ Ω)
    (hμσ : ∀ x, μ (σ x) = μ x)
    (hflip : ∀ x, χ (σ x) = if bad x then -χ x else χ x) :
    |∑ x : Ω, μ x * χ x| ≤ 1 - (∑ x : Ω, if bad x then μ x else 0) := by
  have hinvariant : (∑ x : Ω, μ x * χ x) = ∑ x : Ω, μ x * χ (σ x) := by
    have hh := Equiv.sum_comp σ (fun x => μ x * χ x)
    simpa only [hμσ] using hh.symm
  have hcancel : (∑ x : Ω, μ x * χ x) =
      ∑ x : Ω, if bad x then 0 else μ x * χ x := by
    have htwice : 2 * (∑ x : Ω, μ x * χ x) =
        2 * (∑ x : Ω, if bad x then 0 else μ x * χ x) := by
      calc
        _ = (∑ x : Ω, μ x * χ x) + (∑ x : Ω, μ x * χ (σ x)) := by rw [← hinvariant]; ring
        _ = ∑ x : Ω, (μ x * χ x + μ x * χ (σ x)) := (Finset.sum_add_distrib).symm
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hflip]
          split_ifs <;> ring
    linarith only [htwice]
  have hgoodmass : (∑ x : Ω, if bad x then 0 else μ x) =
      1 - (∑ x : Ω, if bad x then μ x else 0) := by
    have hh : (∑ x : Ω, if bad x then 0 else μ x) +
        (∑ x : Ω, if bad x then μ x else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hmass]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    linarith only [hh]
  rw [hcancel, ← hgoodmass]
  calc
    _ ≤ ∑ x : Ω, |if bad x then 0 else μ x * χ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hb : bad x
      · simp only [hb, ite_true, abs_zero, le_refl]
      · simp only [hb, ite_false, abs_mul, abs_of_nonneg (hμ x)]
        exact (mul_le_mul_of_nonneg_left (hχ x) (hμ x)).trans_eq (mul_one _)

/-- Swapping two coordinates, one inside a binary mask and one outside,
reverses its character precisely when the two word bits differ. -/
theorem binary_mask_swap_sign {I : Type*} [Fintype I] [DecidableEq I]
    (v x : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0) :
    binarySign (∑ k : I, v k * x (Equiv.swap i j k)) =
      if x i ≠ x j then -binarySign (∑ k : I, v k * x k)
      else binarySign (∑ k : I, v k * x k) := by
  have hsum : (∑ k : I, v k * x (Equiv.swap i j k)) =
      (∑ k : I, v k * x k) + x i + x j := by
    have hparts (f : I → ZMod 2) : (∑ k : I, f k) =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      have hi := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ i)
      have hj := Finset.sum_erase_add (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      linear_combination -hi - hj
    rw [hparts (fun k => v k * x (Equiv.swap i j k)), hparts (fun k => v k * x k)]
    have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, v k * x (Equiv.swap i j k)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, v k * x k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_erase.mp hk
      have hk'' := Finset.mem_erase.mp hk'.2
      rw [Equiv.swap_apply_of_ne_of_ne hk''.1 hk'.1]
    rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right, hvi, hvj]
    simp only [one_mul, zero_mul, add_zero]
    have hdouble : x i + x i = 0 := ZModModule.add_self (x i)
    linear_combination -hdouble
  rw [hsum, binarySign_add, binarySign_add]
  by_cases hx : x i = x j
  · simp only [hx, ne_eq, not_true_eq_false, ite_false]
    have hh : binarySign (x j) * binarySign (x j) = 1 := by
      rw [← binarySign_add, ZModModule.add_self]
      rfl
    rw [mul_assoc, hh, mul_one]
  · simp only [hx, ne_eq, not_false_eq_true, ite_true]
    have hh : binarySign (x i) * binarySign (x j) = -1 := by
      rw [← binarySign_add]
      have hne : x i + x j ≠ 0 := by
        intro h
        have hi : x i = x j := by
          have hh' := congrArg (fun t : ZMod 2 => t + x j) h
          simpa [add_assoc, ZModModule.add_self] using hh'
        exact hx hi
      simp [binarySign, hne]
    rw [mul_assoc, hh, mul_neg_one]

/-- Coordinate-swap cancellation for any invariant binary word law.
The fixed-weight sphere will supply this invariance and the disagreement mass. -/
theorem binary_mask_gap_of_swap_invariant {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (hμswap : ∀ x, μ (fun k => x (Equiv.swap i j k)) = μ x) :
    |∑ x : I → ZMod 2, μ x * binarySign (∑ k, v k * x k)| ≤
      1 - (∑ x : I → ZMod 2, if x i ≠ x j then μ x else 0) := by
  let σ : (I → ZMod 2) ≃ (I → ZMod 2) :=
    Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (ZMod 2))
  apply character_gap_of_sign_reversing_equiv μ (fun x => binarySign (∑ k, v k * x k))
    hμ hmass (fun x => (binarySign_abs _).le) (fun x => x i ≠ x j) σ
  · intro x
    change μ (fun k => x (Equiv.swap i j k)) = μ x
    exact hμswap x
  · intro x
    change binarySign (∑ k, v k * x (Equiv.swap i j k)) = _
    exact binary_mask_swap_sign v x i j hij hvi hvj

end BinaryAdjacencyRank
