module

public import BinaryAdjacencyRank.ZonotopeDuality
public import Mathlib.Analysis.InnerProductSpace.Dual

public section
open scoped Classical BigOperators RealInnerProductSpace
namespace BinaryAdjacencyRank

/-- A lower support-function bound contains the corresponding Hilbert
ball in the finite zonotope. This makes the convex-separation step in the
transfer construction explicit. -/
theorem exists_bounded_combination_of_norm_support {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [DecidableEq J] (v : J → E) (K R : ℝ) (hK : 0 ≤ K)
    (hsupport : ∀ y : E, R * ‖y‖ ≤ K * (∑ j, abs (inner ℝ (v j) y)))
    (u : E) (hu : ‖u‖ ≤ R) :
    ∃ a : J → ℝ, (∀ j, |a j| ≤ K) ∧ (∑ j, a j • v j) = u := by
  apply exists_bounded_combination_of_dual_support v K hK u
  intro f
  obtain ⟨y, hy⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  have hfy (x : E) : f x = inner ℝ y x := by rw [← hy, InnerProductSpace.toDual_apply_apply]
  have heq : (∑ j, |f (v j)|) = ∑ j, abs (inner ℝ (v j) y) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfy, real_inner_comm]
  rw [heq]
  calc
    f u = inner ℝ y u := hfy u
    _ ≤ abs (inner ℝ y u) := le_abs_self _
    _ ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * R := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = R * ‖y‖ := mul_comm _ _
    _ ≤ _ := hsupport y

end BinaryAdjacencyRank
