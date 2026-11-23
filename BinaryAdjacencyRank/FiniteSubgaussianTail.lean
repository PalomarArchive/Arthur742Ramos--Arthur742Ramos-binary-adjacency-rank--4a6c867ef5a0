module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite MGF bound gives the uniform two-sided tail estimate with
explicit constants, without introducing a measure-space representation. -/
theorem finite_subgaussian_abs_tail {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hmgf : ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * Y x)) ≤ Real.exp (t ^ 2))
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ x : Ω, if ε ≤ |Y x| then μ x else 0) ≤ 2 * Real.exp (-ε ^ 2 / 4) := by
  let t := ε / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpoint (x : Ω) : (if ε ≤ |Y x| then μ x else 0) ≤
      μ x * (Real.exp (t * (Y x - ε)) + Real.exp (t * (-Y x - ε))) := by
    by_cases hx : ε ≤ |Y x|
    · simp only [hx, ite_true]
      have hsum : 1 ≤ Real.exp (t * (Y x - ε)) + Real.exp (t * (-Y x - ε)) := by
        rcases le_abs.mp hx with hp | hn
        · have hh : 1 ≤ Real.exp (t * (Y x - ε)) :=
            (Real.one_le_exp_iff).mpr (mul_nonneg ht (sub_nonneg.mpr hp))
          linarith only [hh, (Real.exp_pos (t * (-Y x - ε))).le]
        · have hh : 1 ≤ Real.exp (t * (-Y x - ε)) :=
            (Real.one_le_exp_iff).mpr (mul_nonneg ht (sub_nonneg.mpr hn))
          linarith only [hh, (Real.exp_pos (t * (Y x - ε))).le]
      have hh := mul_le_mul_of_nonneg_left hsum (hμ x)
      simpa only [mul_one] using hh
    · simp only [hx, ite_false]
      exact mul_nonneg (hμ x) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  have heq :
      (∑ x : Ω, μ x * (Real.exp (t * (Y x - ε)) + Real.exp (t * (-Y x - ε)))) =
      Real.exp (-t * ε) * ((∑ x : Ω, μ x * Real.exp (t * Y x)) +
        (∑ x : Ω, μ x * Real.exp ((-t) * Y x))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [show t * (Y x - ε) = -t * ε + t * Y x by ring,
      show t * (-Y x - ε) = -t * ε + (-t) * Y x by ring, Real.exp_add, Real.exp_add]
    ring
  rw [heq] at hsum
  have hpos := hmgf t
  have hneg := hmgf (-t)
  rw [neg_sq] at hneg
  calc
    _ ≤ Real.exp (-t * ε) * ((∑ x : Ω, μ x * Real.exp (t * Y x)) +
        (∑ x : Ω, μ x * Real.exp ((-t) * Y x))) := hsum
    _ ≤ Real.exp (-t * ε) * (2 * Real.exp (t ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hpos, hneg]) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      dsimp [t]
      ring

end BinaryAdjacencyRank
