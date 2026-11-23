module

public import BinaryAdjacencyRank.BinarySpectrum
public import BinaryAdjacencyRank.DualityStage

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal spectrum is bounded by a single explicit logarithmic loss.
This is the form used when choosing the uniform parameters in Section 2.1. -/
theorem binarySpectrum_card_le_exp_loss {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ) (hlam : 0 < lam)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (K : ℝ) (hK : 1 < K) :
    ((binarySpectrum f X η).card : ℝ) ≤
      Real.exp (dualityLogLoss η n K (dualityStage n K) * (1 + Real.log 2 / lam)) := by
  let t := dualityStage n K
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hcard := binarySpectrum_card_bound f X hX lam hlam hmass n hdim η hη₀ hη₁
    K hKpos t (dualityStage_power _ n hdim K hK)
  have hp := dualityRowFraction_pos η hη₀ n K hKpos t
  obtain ⟨hrow, hcol⟩ := duality_neg_logs_le η hη₀ hη₁ n K hK.le t
  have hform (x p : ℝ) (hp : 0 < p) : Real.exp x / p = Real.exp (x - Real.log p) := by
    rw [Real.exp_sub, Real.exp_log hp]
  rw [hform _ _ hp] at hcard
  apply hcard.trans
  apply Real.exp_le_exp.mpr
  have hnumeric (l p q H : ℝ) (hl : 0 < l)
      (hr : -Real.log p ≤ H) (hc : -Real.log q ≤ H) :
      (-Real.log q / l) * Real.log 2 - Real.log p ≤ H * (1 + Real.log 2 / l) := by
    have hm := mul_le_mul_of_nonneg_right hc
      (div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hl.le)
    calc
      _ = -Real.log q * (Real.log 2 / l) + -Real.log p := by ring
      _ ≤ H * (Real.log 2 / l) + H := add_le_add hm hr
      _ = _ := by ring
  exact hnumeric _ _ _ _ hlam hrow hcol

/-- A finite numerical budget implies the target exp(κz) spectrum bound.
The budget is explicit; no asymptotic or sufficiently-large assumption is
silently used by this theorem. -/
theorem binarySpectrum_card_le_exp_budget {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ) (hlam : 0 < lam)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (K : ℝ) (hK : 1 < K)
    (κ z : ℝ) (hbudget : dualityLogLoss η n K (dualityStage n K) *
      (1 + Real.log 2 / lam) ≤ κ * z) :
    ((binarySpectrum f X η).card : ℝ) ≤ Real.exp (κ * z) := by
  exact (binarySpectrum_card_le_exp_loss f X hX lam hlam hmass n hdim η hη₀ hη₁ K hK).trans
    (Real.exp_le_exp.mpr hbudget)

end BinaryAdjacencyRank
