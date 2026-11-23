module

public import BinaryAdjacencyRank.CountingFourier

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A probability weight's counting Fourier coefficients have magnitude
at most one. -/
theorem probability_fourier_abs_le_one {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (L : Module.Dual (ZMod 2) E) : |∑ x : E, μ x * binarySign (L x)| ≤ 1 := by
  calc
    _ ≤ ∑ x : E, |μ x * binarySign (L x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : E, μ x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [abs_mul, abs_of_nonneg (hμ x), binarySign_abs, mul_one]
    _ = 1 := hmass

/-- Counting inversion bounds the relative error of every atom by the
sum of its nontrivial Fourier magnitudes. -/
theorem fourier_atom_error_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) (v : E) :
    |(Fintype.card E : ℝ) * μ v - 1| ≤
      ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0,
        |∑ x : E, μ x * binarySign (L x)| := by
  have hinv := counting_fourier_inversion μ v
  rw [binary_dual_card] at hinv
  have hzero : (∑ x : E, μ x * binarySign ((0 : Module.Dual (ZMod 2) E) x)) *
      binarySign ((0 : Module.Dual (ZMod 2) E) v) = 1 := by simp [binarySign, hmass]
  have herase := Finset.sum_erase_add (Finset.univ : Finset (Module.Dual (ZMod 2) E))
    (fun L => (∑ x : E, μ x * binarySign (L x)) * binarySign (L v)) (Finset.mem_univ 0)
  rw [hzero] at herase
  have heq : (Fintype.card E : ℝ) * μ v - 1 =
      ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0,
        (∑ x : E, μ x * binarySign (L x)) * binarySign (L v) := by linarith only [hinv, herase]
  rw [heq]
  calc
    _ ≤ ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0,
        |(∑ x : E, μ x * binarySign (L x)) * binarySign (L v)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, binarySign_abs, mul_one]

/-- A relative bound on each atom gives the same relative bound for every
event, including events with arbitrarily small uniform probability. -/
theorem event_mass_le_of_atom_upper {E : Type*} [Fintype E] (μ : E → ℝ)
    (P : Finset E) (C : ℝ) (hupper : ∀ x ∈ P, μ x ≤ C / Fintype.card E) :
    (∑ x ∈ P, μ x) ≤ C * ((P.card : ℝ) / Fintype.card E) := by
  calc
    _ ≤ ∑ _x ∈ P, C / Fintype.card E := Finset.sum_le_sum hupper
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The analogous lower bound also preserves relative error for rare events. -/
theorem event_mass_ge_of_atom_lower {E : Type*} [Fintype E] (μ : E → ℝ)
    (P : Finset E) (C : ℝ) (hlower : ∀ x ∈ P, C / Fintype.card E ≤ μ x) :
    C * ((P.card : ℝ) / Fintype.card E) ≤ ∑ x ∈ P, μ x := by
  calc
    _ = ∑ _x ∈ P, C / Fintype.card E := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hlower

end BinaryAdjacencyRank
