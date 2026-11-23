module

public import BinaryAdjacencyRank.AffineDualityObstruction

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Eliminate the integer codimension in the rectangle obstruction. This
separates the geometric argument from the later uniform parameter estimates. -/
theorem card_bound_of_codimension_obstruction (a p q lam : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hlam : 0 < lam)
    (h : ∃ j : ℕ, p * a ≤ (2 : ℝ) ^ j ∧ q ≤ Real.exp (-lam * j)) :
    a ≤ Real.exp ((-Real.log q / lam) * Real.log 2) / p := by
  obtain ⟨j, hrow, hcol⟩ := h
  have hlog := Real.log_le_log hq hcol
  rw [Real.log_exp] at hlog
  have hj : (j : ℝ) ≤ -Real.log q / lam := (le_div_iff₀ hlam).mpr (by linarith)
  have hexp : (2 : ℝ) ^ j ≤ Real.exp ((-Real.log q / lam) * Real.log 2) := by
    calc
      _ = Real.exp ((j : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (Real.log_pos (by norm_num)).le)
  exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hrow.trans hexp)

/-- A fully finite small-spectrum bound for a physical-vertex law satisfying
affine anticoncentration. All multiplicities are retained, and all losses are
explicit. The manuscript's exponential-in-z estimate follows after proving
its uniform parameter comparisons. -/
theorem small_spectrum_finite_bound {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ) (hlam : 0 < lam)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (A : Finset (Module.Dual (ZMod 2) E)) (hA : A.Nonempty)
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hspec : ∀ L ∈ A, η * X.card ≤ |∑ v ∈ X, binarySign (L (f v))|)
    (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ Module.finrank (ZMod 2) E < K ^ t) :
    let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
    let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
    let p := (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
      ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)
    let q := (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)
    (A.card : ℝ) ≤ Real.exp ((-Real.log q / lam) * Real.log 2) / (p / 2) := by
  obtain ⟨S, hSA, hS, hhalf, hbias⟩ := exists_half_same_sign_sum A hA
    (fun L => ∑ v ∈ X, binarySign (L (f v))) (η * X.card) hspec
  have hbias' : η * S.card * X.card ≤ |∑ L ∈ S, ∑ v ∈ X, binarySign (L (f v))| := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hbias
  obtain ⟨j, _, hrow, hcol⟩ := approximate_duality_affine_obstruction f X hX lam hmass S hS
    n hdim η hη₀ hη₁ hbias' K hK t hpower
  dsimp only
  let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  let p := (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
    ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)
  let q := (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)
  have hτ := dualityBiasThreshold_pos (η / 2) (by positivity : 0 < η / 2) t
  have hQ : 0 < Q := mul_pos (sq_pos_of_pos (div_pos (by positivity) hτ)) hK
  have hR : 0 < R := by dsimp [R]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hhalfR : (A.card : ℝ) ≤ 2 * S.card := by exact_mod_cast hhalf
  have hscale (a s z p : ℝ) (hp : 0 ≤ p) (hhalf : a ≤ 2 * s)
      (hr : p * s ≤ z) : p / 2 * a ≤ z := by
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hp, hr]
  exact card_bound_of_codimension_obstruction (A.card : ℝ) (p / 2) q lam (by positivity)
    hq hlam ⟨j, hscale _ _ _ p hp.le hhalfR hrow, hcol⟩

end BinaryAdjacencyRank
