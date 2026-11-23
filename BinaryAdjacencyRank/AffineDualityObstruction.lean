module

public import BinaryAdjacencyRank.IndexedApproximateDuality
public import BinaryAdjacencyRank.RectangleAnnihilator

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Global bias and affine anticoncentration force two incompatible demands
on one codimension. This combines the fully quantitative approximate-duality
iteration with the annihilator geometry used to prove the small-spectrum
estimate (2.4). Uniform asymptotic choices of η,K,t remain a separate step. -/
theorem approximate_duality_affine_obstruction {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (A : Finset (Module.Dual (ZMod 2) E)) (hA : A.Nonempty)
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hbias : η * A.card * X.card ≤ |∑ L ∈ A, ∑ v ∈ X, binarySign (L (f v))|)
    (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ Module.finrank (ZMod 2) E < K ^ t) :
    ∃ j : ℕ, j ≤ Module.finrank (ZMod 2) E ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
         ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (2 : ℝ) ^ j) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ) ≤
         Real.exp (-lam * j)) := by
  let : Finite (Module.Dual (ZMod 2) E) := Module.finite_of_finite (ZMod 2)
  let : Fintype (Module.Dual (ZMod 2) E) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Dual (ZMod 2) E) =
      2 ^ Module.finrank (ZMod 2) E := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  have hambient : Fintype.card (Module.Dual (ZMod 2) E) ≤ 2 ^ n := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide) hdim
  have hpower' : (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) < K ^ t := by
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hpower
  obtain ⟨T, I, _, hIX, hT, _, hrow, hcol, c, hc⟩ :=
    approximate_duality_indexed (LinearMap.id : Module.Dual (ZMod 2) E →ₗ[ZMod 2]
      E →ₗ[ZMod 2] ZMod 2) A f X hA hX n hambient η hη₀ hη₁ hbias K hK t hpower'
  let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  let p := (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
    ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)
  let q := (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)
  have hcol' : q * X.card ≤ (I.card : ℝ) := by
    dsimp only [q]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
    have hform (a b c : ℝ) : a * b / c = (a / c) * b := by ring
    change dualityBiasThreshold (η / 2) t ^ 2 * X.card / (4 * R ^ (12 : ℕ)) ≤
      (2 ^ t : ℝ) * I.card at hcol
    rw [hform] at hcol
    simpa only [mul_comm] using hcol
  exact rectangle_obstruction_of_affine_mass f X hX lam hmass A T hT I hIX p q hrow hcol' c hc

end BinaryAdjacencyRank
