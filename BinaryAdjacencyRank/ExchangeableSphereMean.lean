module
public import BinaryAdjacencyRank.SphereParity
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The binary sign is one minus twice the one-bit indicator. -/
theorem binary_sign_indicator_identity (a : ZMod 2) :
    binarySign a = 1 - 2 * (if a = 1 then (1 : ℝ) else 0) := by
  by_cases h : a = 1
  · norm_num [h,binarySign]
  · have hz := binary_one_indicator a
    rw [if_neg h] at hz
    simp [← hz,binarySign]

/-- Every coordinate has mean k/n in an exchangeable normalized law
supported on words of weight k. -/
theorem exchangeable_fixed_weight_coordinate_mean {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hmass : ∑ x, μ x = 1) (k : ℕ)
    (hsupport : ∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k)
    (hswap : ∀ i j x, μ (fun l => x (Equiv.swap i j l)) = μ x) (j : I) :
    (∑ x : I → ZMod 2, μ x * (if x j = 1 then (1 : ℝ) else 0)) = (k : ℝ) / Fintype.card I := by
  classical
  let p : I → ℝ := fun i => ∑ x : I → ZMod 2, μ x * (if x i = 1 then (1 : ℝ) else 0)
  have hequal (i : I) : p i = p j := by
    let e : (I → ZMod 2) ≃ (I → ZMod 2) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)
    have hμe (x : I → ZMod 2) : μ (e x) = μ x := hswap i j x
    have heval (x : I → ZMod 2) : e x i = x j := by
      change x ((Equiv.swap i j).symm i) = x j
      rw [Equiv.symm_swap,Equiv.swap_apply_left]
    have hh := Equiv.sum_comp e (fun x : I → ZMod 2 => μ x * (if x i = 1 then (1 : ℝ) else 0))
    simpa only [hμe,heval] using hh.symm
  have hpoint (x : I → ZMod 2) : μ x * (∑ i : I, if x i = 1 then (1 : ℝ) else 0) = μ x * k := by
    by_cases hx : μ x = 0
    · simp only [hx,zero_mul]
    · rw [Finset.sum_boole,hsupport x hx]
  have hsum : (∑ i : I, p i) = k := by
    dsimp only [p]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hpoint]
    rw [← Finset.sum_mul,hmass,one_mul]
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  have hall : (∑ i : I, p i) = (Fintype.card I : ℝ) * p j := by simp only [hequal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using hall.symm.trans hsum

/-- The first-coordinate Fourier coefficient of an exchangeable weight-k
law is exactly one minus twice k/n. -/
theorem exchangeable_fixed_weight_coordinate_character {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hmass : ∑ x, μ x = 1) (k : ℕ)
    (hsupport : ∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k)
    (hswap : ∀ i j x, μ (fun l => x (Equiv.swap i j l)) = μ x) (j : I) :
    (∑ x : I → ZMod 2, μ x * binarySign (x j)) = 1 - 2 * (k : ℝ) / Fintype.card I := by
  simp_rw [binary_sign_indicator_identity,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,hmass]
  have he : (∑ x : I → ZMod 2, μ x * (2 * (if x j = 1 then (1 : ℝ) else 0))) =
      2 * ∑ x : I → ZMod 2, μ x * (if x j = 1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,exchangeable_fixed_weight_coordinate_mean μ hmass k hsupport hswap j]
  ring
end BinaryAdjacencyRank
