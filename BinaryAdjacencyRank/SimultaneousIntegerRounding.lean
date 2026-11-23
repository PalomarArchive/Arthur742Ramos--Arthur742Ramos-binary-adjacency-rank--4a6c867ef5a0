module

public import BinaryAdjacencyRank.TwoPointIntegerRounding
public import BinaryAdjacencyRank.FiniteIndependentHoeffding
public import BinaryAdjacencyRank.FiniteWeightedChoice

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent two-point rounding preserves every coefficient capacity
and controls all finitely many coordinate errors at once. -/
theorem exists_simultaneous_integer_rounding (J t K : ℕ) (hJ : 0 < J)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (v : Fin J → Fin t → ℝ) (hv : ∀ j i, |v j i| ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hbudget : 2 * (t : ℝ) * Real.exp (-τ ^ 2 / (4 * J)) < 1) :
    ∃ z : Fin J → ℤ, (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧
      ∀ i, |∑ j, ((z j : ℝ) - a j) * v j i| < τ := by
  classical
  letI : NeZero J := ⟨Nat.ne_of_gt hJ⟩
  choose μ r h using (fun j : Fin J => exists_two_point_integer_rounding (a j) K (ha j))
  have hμ (j : Fin J) (b : Bool) : 0 ≤ μ j b := (h j).1 b
  have hmass (j : Fin J) : (∑ b, μ j b) = 1 := (h j).2.1
  have hmean (j : Fin J) : (∑ b, μ j b * (r j b : ℝ)) = a j := (h j).2.2.1
  have hcap (j : Fin J) (b : Bool) : |(r j b : ℝ)| ≤ (K : ℝ) := (h j).2.2.2.1 b
  have herr (j : Fin J) (b : Bool) : |(r j b : ℝ) - a j| ≤ 1 := (h j).2.2.2.2 b
  let ν : (Fin J → Bool) → ℝ := fun ω => ∏ j, μ j (ω j)
  have hν (ω : Fin J → Bool) : 0 ≤ ν ω := Finset.prod_nonneg (fun j _ => hμ j _)
  have hνmass : (∑ ω, ν ω) = 1 := finite_independent_mass μ hmass
  let Z : Fin t → Fin J → Bool → ℝ := fun i j b => ((r j b : ℝ) - a j) * v j i
  have hZmean (i : Fin t) (j : Fin J) : (∑ b, μ j b * Z i j b) = 0 := by
    calc
      _ = v j i * ((∑ b : Bool, μ j b * (r j b : ℝ)) - a j * (∑ b : Bool, μ j b)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        dsimp [Z]
        ring
      _ = _ := by rw [hmean, hmass]; ring
  have hZbound (i : Fin t) (j : Fin J) (b : Bool) : |Z i j b| ≤ 1 := by
    rw [show Z i j b = ((r j b : ℝ) - a j) * v j i from rfl, abs_mul]
    have hh := mul_le_mul (herr j b) (hv j i) (abs_nonneg (v j i)) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using hh
  let bad : Fin t → Finset (Fin J → Bool) := fun i =>
    Finset.univ.filter (fun ω => τ ≤ |∑ j, Z i j (ω j)|)
  have hbad (i : Fin t) (_ : i ∈ (Finset.univ : Finset (Fin t))) :
      (∑ ω ∈ bad i, ν ω) ≤ 2 * Real.exp (-τ ^ 2 / (4 * J)) := by
    have hh := finite_independent_bounded_sum_abs_tail μ (Z i) hμ hmass (hZmean i) (hZbound i) τ hτ
    simpa only [bad, Finset.sum_filter, ν, Fintype.card_fin] using hh
  obtain ⟨ω, hω⟩ := exists_finite_weighted_simultaneous_good ν hν hνmass Finset.univ bad
    (fun _ => 2 * Real.exp (-τ ^ 2 / (4 * J))) hbad (by
      calc
        _ = 2 * (t : ℝ) * Real.exp (-τ ^ 2 / (4 * J)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ < _ := hbudget)
  refine ⟨(fun j => r j (ω j)), (fun j => hcap j (ω j)), ?_⟩
  intro i
  have hh := hω i (Finset.mem_univ i)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  exact lt_of_not_ge hh

end BinaryAdjacencyRank
