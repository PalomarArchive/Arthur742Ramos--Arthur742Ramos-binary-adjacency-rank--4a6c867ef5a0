module

public import BinaryAdjacencyRank.UniformTraceBudgets
public import BinaryAdjacencyRank.TraceConditioningBudget
public import BinaryAdjacencyRank.BankFourierTransfer

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Uniform trace-cell estimates with all numerical error and conditioning
budgets discharged, for any bank inheriting the original affine mass bound. -/
theorem eventually_uniform_traceCell_lemma (c₀ C₁ : ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
    ∀ {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
      [FiniteDimensional (ZMod 2) E] (f : V → E) (X B : Finset V),
    X.Nonempty → B.Nonempty → B ⊆ X →
    ∀ (P : ℝ), 1 ≤ P → (X.card : ℝ) ≤ 2 * P * B.card →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
      [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
    (Module.finrank (ZMod 2) D : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
    ∀ (S : Finset (Module.Dual (ZMod 2) E)), IsProtected D S → 0 ∈ S →
    ∀ (α : Module.Dual (ZMod 2) D),
    (∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ Real.exp (-z / 10)) →
    (∀ L ≠ 0, |binaryFourier f X L| ≤ 2 * Real.exp (-(c₀ / F)) - 1) →
    (∀ L ∉ S, |binaryFourier f X L| ≤
      Real.exp (-(c₀ / F * z * Real.exp (-C₁ * F ^ 2)))) →
    (∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-(c₀ / F) * j)) →
    let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
    let T := traceCell f B D α
    let W := D.dualCoannihilator
    let b := (Module.finrank (ZMod 2) D : ℝ) + Real.log (4 * P)
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ Real.exp (-θ / 2) ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ Real.exp (-θ / 2)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 → |binaryFourier u T L| ≤ 1 - (c₀ / F) / 4) ∧
        (∀ k : ℕ, (∑ L : Module.Dual (ZMod 2) W, |binaryFourier u T L| ^ (2 * 2 ^ k)) ≤
          Real.exp (Real.exp (-(c₀ / F) * k / 120000) * Real.log (Fintype.card W) +
            (b + 120000) / (c₀ / F))) := by
  filter_upwards [eventually_uniform_trace_budgets c₀ C₁ hc₀ hc₀₁ hC₁] with z hz
  intro F hF hcubic V E instA instM instFD f X B hX hB hBX P hP hsize
    D instD instW instDW hdim S hD hS α happrox hgap hsmall hmass
  dsimp only
  let n := Module.finrank (ZMod 2) D
  let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
  have hcard : (Fintype.card D : ℝ) = (2 : ℝ) ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card]
    push_cast
    rfl
  obtain ⟨hθ, hlam, hlam1, heθ, hd, herr, hegap⟩ := hz F hF hcubic n hdim
  have hεhalf : (2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10)) ≤ 1 / 2 := by
    linarith only [herr, hlam1]
  obtain ⟨hb, hbudget⟩ := trace_conditioning_budget n P
    ((2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10))) hP hεhalf
  apply finite_traceCell_lemma f X B hB D S hD hS α (c₀ / F) θ
    (Real.exp (-z / 10)) (2 * P) ((n : ℝ) + Real.log (4 * P)) hlam hlam1 hθ
    (Real.exp_pos _).le heθ hegap (by linarith only [hP]) hb
    (by rw [hcard]; exact hd) (by rw [hcard]; exact herr) happrox hgap hsmall
  · intro Q j hj
    exact bank_restriction_fraction_le X B hX hBX (2 * P)
      (Real.exp (-(c₀ / F) * j)) (Real.exp_pos _).le hsize
      (fun v => f v ∈ Q) (hmass Q j hj)
  · rw [hcard]
    exact hbudget

end BinaryAdjacencyRank
