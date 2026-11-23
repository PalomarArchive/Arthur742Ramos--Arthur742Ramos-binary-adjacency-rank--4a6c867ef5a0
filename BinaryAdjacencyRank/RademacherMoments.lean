module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Split off one independent binary sign in a physical finite average. -/
theorem rademacher_sum_split (n : ℕ) (a : Fin (n + 1) → ℝ) (g : ℝ → ℝ) :
    (∑ ε : Fin (n + 1) → ZMod 2, g (∑ i, a i * binarySign (ε i))) =
      ∑ ε : Fin n → ZMod 2,
        (g (a 0 + ∑ i, a i.succ * binarySign (ε i)) +
          g (-a 0 + ∑ i, a i.succ * binarySign (ε i))) := by
  have htwo (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    simp
  have hsum (b : ZMod 2) (ε : Fin n → ZMod 2) :
      (∑ i, a i * binarySign ((Fin.cons (α := fun _ : Fin (n + 1) => ZMod 2) b ε) i)) =
        a 0 * binarySign b + ∑ i, a i.succ * binarySign (ε i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2))
    (fun ε => g (∑ i, a i * binarySign (ε i))), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, hsum, htwo]
  apply Finset.sum_congr rfl
  intro ε hε
  norm_num [binarySign]

/-- Exact second and fourth moments of an arbitrary finite real linear
combination of independent uniform binary signs. -/
theorem rademacher_second_fourth_moments (n : ℕ) (a : Fin n → ℝ) :
    (∑ ε : Fin n → ZMod 2, (∑ i, a i * binarySign (ε i)) ^ 2) =
      (2 : ℝ) ^ n * (∑ i, a i ^ 2) ∧
    (∑ ε : Fin n → ZMod 2, (∑ i, a i * binarySign (ε i)) ^ 4) =
      (2 : ℝ) ^ n * (3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₂, h₄⟩ := ih (fun i => a i.succ)
    have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    constructor
    · rw [rademacher_sum_split n a (fun x => x ^ 2)]
      calc
        _ = ∑ ε : Fin n → ZMod 2, (2 * a 0 ^ 2 +
            2 * (∑ i, a i.succ * binarySign (ε i)) ^ 2) := by
          apply Finset.sum_congr rfl
          intro ε hε
          ring
        _ = (2 : ℝ) ^ n * (2 * a 0 ^ 2) + 2 * ((2 : ℝ) ^ n * (∑ i : Fin n, a i.succ ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, h₂]
          simp only [Finset.card_univ, nsmul_eq_mul, hcard]
        _ = _ := by rw [Fin.sum_univ_succ, pow_succ]; ring
    · rw [rademacher_sum_split n a (fun x => x ^ 4)]
      calc
        _ = ∑ ε : Fin n → ZMod 2, (2 * a 0 ^ 4 +
            (12 * a 0 ^ 2) * (∑ i, a i.succ * binarySign (ε i)) ^ 2 +
            2 * (∑ i, a i.succ * binarySign (ε i)) ^ 4) := by
          apply Finset.sum_congr rfl
          intro ε hε
          ring
        _ = (2 : ℝ) ^ n * (2 * a 0 ^ 4) +
            (12 * a 0 ^ 2) * ((2 : ℝ) ^ n * (∑ i : Fin n, a i.succ ^ 2)) +
            2 * ((2 : ℝ) ^ n * (3 * (∑ i : Fin n, a i.succ ^ 2) ^ 2 -
              2 * ∑ i : Fin n, a i.succ ^ 4)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            ← Finset.mul_sum, ← Finset.mul_sum, h₂, h₄]
          simp only [Finset.card_univ, nsmul_eq_mul, hcard]
        _ = _ := by rw [Fin.sum_univ_succ, Fin.sum_univ_succ, pow_succ]; ring

/-- The fourth moment is at most three times the square of the variance,
and in particular at most 12 when the sum of squared coefficients is ≤2. -/
theorem rademacher_fourth_moment_le (n : ℕ) (a : Fin n → ℝ) :
    ((∑ ε : Fin n → ZMod 2, (∑ i, a i * binarySign (ε i)) ^ 4) / (2 : ℝ) ^ n) ≤
      3 * (∑ i, a i ^ 2) ^ 2 := by
  rw [(rademacher_second_fourth_moments n a).2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnonneg : 0 ≤ ∑ i, a i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
  field_simp
  nlinarith only [hnonneg]

end BinaryAdjacencyRank
