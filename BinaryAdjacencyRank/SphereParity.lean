module
public import BinaryAdjacencyRank.SphereCharacterTransfer
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Binary coordinate sum is exactly Hamming weight modulo two. -/
theorem binary_word_sum_eq_support_card {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ZMod 2) :
    (∑ i : I, x i) = ((Finset.univ.filter (fun i => x i = 1)).card : ZMod 2) := by
  have hh := Finset.sum_boole (R := ZMod 2) (fun i => x i = 1) Finset.univ
  simpa only [binary_one_indicator] using hh

/-- Complementary masks differ on a fixed-weight sphere by its fixed
parity character, with the exact sign. -/
theorem complementary_mask_sign_on_sphere {I : Type*} [Fintype I] [DecidableEq I]
    (v x : I → ZMod 2) (k : ℕ)
    (hx : (Finset.univ.filter (fun i => x i = 1)).card = k) :
    binarySign (∑ i, (v i + 1) * x i) =
      binarySign (k : ZMod 2) * binarySign (∑ i, v i * x i) := by
  simp only [add_mul, one_mul, Finset.sum_add_distrib, binarySign_add]
  rw [binary_word_sum_eq_support_card x, hx, mul_comm]

/-- The zero/parity pair contributes two equal main terms whenever the
reference row has the requested sphere parity. -/
theorem sphere_parity_character_main_term {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hmass : ∑ x, μ x = 1) (k : ℕ)
    (hsupport : ∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k)
    (ξ : Module.Dual (ZMod 2) (I → ZMod 2)) (hξ : ∀ x, ξ x = ∑ i, x i)
    (u : I → ZMod 2) (hu : (∑ i : I, u i) = (k : ZMod 2)) :
    binarySign (ξ u) * (∑ x, μ x * binarySign (ξ x)) = 1 := by
  have hx (x : I → ZMod 2) : μ x * binarySign (ξ x) = μ x * binarySign (k : ZMod 2) := by
    by_cases hz : μ x = 0
    · simp only [hz, zero_mul]
    · rw [hξ, binary_word_sum_eq_support_card, hsupport x hz]
  simp_rw [hx]
  rw [← Finset.sum_mul, hmass, one_mul, hξ, hu]
  rw [← binarySign_add, ZModModule.add_self]
  rfl
end BinaryAdjacencyRank
