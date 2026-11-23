module

public import BinaryAdjacencyRank.ConvolutionEnergy

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Iterating a uniform affine contraction gives a geometric transient plus
the equilibrium error. This is the numerical recurrence in (2.5). -/
theorem energy_recurrence_bound (E : ℕ → ℝ) (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (hstep : ∀ n, E (n + 1) ≤ (1 - a) * E n + B) (n : ℕ) :
    E n ≤ (1 - a) ^ n * E 0 + B / a := by
  have hq : 0 ≤ 1 - a := by linarith only [ha₁]
  induction n with
  | zero =>
      simp only [pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg hB ha.le)
  | succ n ih =>
      calc
        _ ≤ (1 - a) * E n + B := hstep n
        _ ≤ (1 - a) * ((1 - a) ^ n * E 0 + B / a) + B :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
        _ = _ := by rw [pow_succ]; field_simp [ha.ne']; ring

/-- The geometric transient in the energy recurrence decays exponentially. -/
theorem energy_recurrence_exp_bound (E : ℕ → ℝ) (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hB : 0 ≤ B) (hE : 0 ≤ E 0) (hstep : ∀ n, E (n + 1) ≤ (1 - a) * E n + B) (n : ℕ) :
    E n ≤ Real.exp (-a * n) * E 0 + B / a := by
  have hq : 0 ≤ 1 - a := by linarith only [ha₁]
  have hqexp : 1 - a ≤ Real.exp (-a) := by linarith only [Real.add_one_le_exp (-a)]
  have hpow := pow_le_pow_left₀ hq hqexp n
  have heq : Real.exp (-a) ^ n = Real.exp (-a * n) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at hpow
  exact (energy_recurrence_bound E a B ha ha₁ hB hstep n).trans
    (add_le_add (mul_le_mul_of_nonneg_right hpow hE) le_rfl)

end BinaryAdjacencyRank
