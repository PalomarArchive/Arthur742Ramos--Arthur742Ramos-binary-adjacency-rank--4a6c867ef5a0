module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.FourierDefinitions
public import Mathlib.Algebra.Group.AddChar

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The binary character takes addition to multiplication. -/
theorem binarySign_add (x y : ZMod 2) : binarySign (x + y) = binarySign x * binarySign y := by
  have hbits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hbits x with rfl | rfl <;> rcases hbits y with rfl | rfl <;>
    norm_num [binarySign, htwo] <;> exact (show (2 : ZMod 2) = 0 by decide)

/-- Each value of a binary character has square one. -/
theorem binarySign_sq (x : ZMod 2) : binarySign x ^ 2 = 1 := by
  unfold binarySign
  split_ifs <;> norm_num

/-- Every binary character value has absolute value one. -/
theorem binarySign_abs (x : ZMod 2) : |binarySign x| = 1 := by
  unfold binarySign
  split_ifs <;> norm_num

/-- Equality of binary character values detects equality of bits. -/
theorem binarySign_injective : Function.Injective binarySign := by
  intro x y h
  have hbits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hbits x with rfl | rfl <;> rcases hbits y with rfl | rfl
  all_goals first | rfl | (exfalso; norm_num [binarySign] at h)

/-- A binary linear form viewed as a real additive character. -/
@[expose] def binaryAddChar {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : AddChar E ℝ where
  toFun := fun x => binarySign (L x)
  map_zero_eq_one' := by simp [binarySign]
  map_add_eq_mul' x y := by simpa only [map_add] using binarySign_add (L x) (L y)

/-- The additive character is trivial exactly when its linear form vanishes. -/
theorem binaryAddChar_eq_zero_iff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : binaryAddChar L = 0 ↔ L = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun ψ : AddChar E ℝ => ψ x) h
    apply binarySign_injective
    simpa [binaryAddChar, binarySign] using hh
  · rintro rfl
    ext x
    simp [binaryAddChar, binarySign]

/-- Orthogonality for a binary linear form, with counting measure. -/
theorem sum_binarySign_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) :
    ∑ x : E, binarySign (L x) = if L = 0 then (Fintype.card E : ℝ) else 0 := by
  change (∑ x : E, binaryAddChar L x) = _
  simp only [AddChar.sum_eq_ite, binaryAddChar_eq_zero_iff]

/-- Parseval in counting normalization, expressed directly as collisions of
linear trace records. The second variable set may carry arbitrary repeated
trace values; physical points are never deduplicated. -/
theorem binary_pairing_parseval_collisions {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (Y : Finset F) :
    (∑ x : E, (∑ y ∈ Y, binarySign (B x y)) ^ 2) =
      (Fintype.card E : ℝ) *
        ((Y ×ˢ Y).filter (fun yz => B.flip yz.1 = B.flip yz.2)).card := by
  have hprod (x : E) (y z : F) :
      binarySign (B x y) * binarySign (B x z) = binarySign ((B.flip y - B.flip z) x) := by
    rw [show (B.flip y - B.flip z) x = B x y - B x z from rfl]
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, binarySign_add]
  calc
    _ = ∑ y ∈ Y, ∑ z ∈ Y, ∑ x : E, binarySign ((B.flip y - B.flip z) x) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      exact Finset.sum_congr rfl (fun x _ => by simpa only [mul_comm] using hprod x y z)
    _ = ∑ y ∈ Y, ∑ z ∈ Y,
        if B.flip y = B.flip z then (Fintype.card E : ℝ) else 0 := by
      simp only [sum_binarySign_linear, sub_eq_zero]
    _ = ∑ p ∈ Y ×ˢ Y,
        if B.flip p.1 = B.flip p.2 then (Fintype.card E : ℝ) else 0 := by
      exact (Finset.sum_product' Y Y (fun y z =>
        if B.flip y = B.flip z then (Fintype.card E : ℝ) else 0)).symm
    _ = _ := by simp [Finset.sum_ite, mul_comm]

end BinaryAdjacencyRank
