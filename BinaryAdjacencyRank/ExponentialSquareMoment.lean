module

public import BinaryAdjacencyRank.ExponentialTailMoment
public import BinaryAdjacencyRank.FiniteSubgaussianTail

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Discretizing X²/16 turns the sub-Gaussian tail into a geometric tail
with rate four, retaining exact physical weights. -/
theorem floor_square_tail_of_subgaussian {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (htail : ∀ ε : ℝ, 0 ≤ ε →
      (∑ x : Ω, if ε ≤ |X x| then μ x else 0) ≤ 2 * Real.exp (-ε ^ 2 / 4)) (q : ℕ) :
    (∑ x : Ω, if q ≤ ⌊X x ^ 2 / 16⌋₊ then μ x else 0) ≤ Real.exp (Real.log 2 - 4 * q) := by
  have hevent : (∑ x : Ω, if q ≤ ⌊X x ^ 2 / 16⌋₊ then μ x else 0) ≤
      ∑ x : Ω, if Real.sqrt (16 * (q : ℝ)) ≤ |X x| then μ x else 0 := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases hq : q ≤ ⌊X x ^ 2 / 16⌋₊
    · have hqR : (q : ℝ) ≤ X x ^ 2 / 16 :=
        (by exact_mod_cast hq : (q : ℝ) ≤ (⌊X x ^ 2 / 16⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hsqrt : Real.sqrt (16 * (q : ℝ)) ≤ |X x| := Real.sqrt_le_iff.mpr
        ⟨abs_nonneg _, by rw [sq_abs]; linarith only [hqR]⟩
      simp only [hq, hsqrt, ite_true, le_refl]
    · simp only [hq, ite_false]
      split_ifs; exact hμ x; rfl
  have hh := htail (Real.sqrt (16 * (q : ℝ))) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 16 * (q : ℝ))] at hh
  have heq : 2 * Real.exp (-(16 * (q : ℝ)) / 4) = Real.exp (Real.log 2 - 4 * (q : ℝ)) := by
    rw [show Real.log 2 - 4 * (q : ℝ) = Real.log 2 + (-(16 * (q : ℝ)) / 4) by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hevent.trans (hh.trans_eq heq)

/-- A uniform sub-Gaussian tail yields an absolute exponential-square
moment bound, by finite level decomposition and a geometric tail sum. -/
theorem exponential_square_moment_of_subgaussian_tail {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (htail : ∀ ε : ℝ, 0 ≤ ε →
      (∑ x : Ω, if ε ≤ |X x| then μ x else 0) ≤ 2 * Real.exp (-ε ^ 2 / 4)) :
    (∑ x : Ω, μ x * Real.exp (X x ^ 2 / 16)) ≤ 3 * Real.exp 1 := by
  let W : Ω → ℕ := fun x => ⌊X x ^ 2 / 16⌋₊
  let d := Finset.univ.sup W
  have hW : ∀ x, W x ≤ d := fun x => Finset.le_sup (Finset.mem_univ x)
  have hpositive : (∑ x : Ω, if 0 < W x then μ x else 0) ≤ 1 := by
    rw [← hmass]
    apply Finset.sum_le_sum
    intro x hx
    split_ifs; rfl; exact hμ x
  have hraw := exponential_moment_of_two_tail_bounds μ W hμ d 0 hW 1 (Real.log 2) 4 1
    (by norm_num) (by norm_num) hpositive
    (fun q hq => floor_square_tail_of_subgaussian μ X hμ htail q)
  have hdecay : Real.exp (Real.log 2 - 3) ≤ 1 / 2 := by
    have hh : 4 ≤ Real.exp (3 : ℝ) := by linarith only [Real.add_one_le_exp (3 : ℝ)]
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hh]
  have hposmoment : (∑ x : Ω, if 0 < W x then μ x * Real.exp (W x) else 0) ≤ 2 := by
    norm_num at hraw
    linarith only [hraw, hdecay]
  have hfull : (∑ x : Ω, μ x * Real.exp (W x)) ≤ 3 := by
    have hh := exponential_moment_le_one_add_exceptional μ W hμ hmass 1 2
      (by simpa only [one_mul] using hposmoment)
    simp only [one_mul] at hh
    linarith only [hh]
  have hpoint (x : Ω) : μ x * Real.exp (X x ^ 2 / 16) ≤ Real.exp 1 * (μ x * Real.exp (W x)) := by
    have hh : Real.exp (X x ^ 2 / 16) ≤ Real.exp 1 * Real.exp (W x) := by
      calc
        _ ≤ Real.exp ((W x : ℝ) + 1) := Real.exp_le_exp.mpr (Nat.lt_floor_add_one _).le
        _ = _ := by rw [Real.exp_add]; ring
    have hm := mul_le_mul_of_nonneg_left hh (hμ x)
    nlinarith only [hm]
  calc
    _ ≤ ∑ x : Ω, Real.exp 1 * (μ x * Real.exp (W x)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = Real.exp 1 * (∑ x : Ω, μ x * Real.exp (W x)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 1 * 3 := mul_le_mul_of_nonneg_left hfull (Real.exp_pos _).le
    _ = _ := by ring

/-- MGF form of the same uniform exponential-square bound. -/
theorem finite_subgaussian_exponential_square {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmgf : ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * X x)) ≤ Real.exp (t ^ 2)) :
    (∑ x : Ω, μ x * Real.exp (X x ^ 2 / 16)) ≤ 3 * Real.exp 1 := by
  exact exponential_square_moment_of_subgaussian_tail μ X hμ hmass
    (fun ε hε => finite_subgaussian_abs_tail μ X hμ hmgf ε hε)

end BinaryAdjacencyRank
