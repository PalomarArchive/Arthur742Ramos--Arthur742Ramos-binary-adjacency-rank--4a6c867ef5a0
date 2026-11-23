module

public import BinaryAdjacencyRank.TraceParameterBudget
public import BinaryAdjacencyRank.TraceCellMoments

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite quantitative trace-cell Lemma 3, with all error absorption and
weighted moment inputs proved. The remaining asymptotic task is to verify
these explicit budgets for the graph construction's parameter choices. -/
theorem finite_traceCell_lemma {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (f : V → E) (X B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (lam θ e M b : ℝ)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hθ : 16 ≤ θ) (he₀ : 0 ≤ e)
    (heθ : e ≤ Real.exp (-θ)) (helam : e ≤ lam / 2) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hdim : (Fintype.card D : ℝ) ≤ Real.exp (θ / 4))
    (herror : (Fintype.card D : ℝ) * (Real.exp (-θ) + e) ≤ lam / 16)
    (happrox : ∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ e)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ 2 * Real.exp (-lam) - 1)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ Real.exp (-θ))
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - (Fintype.card D : ℝ) * (Real.exp (-θ) + e)) * M ≤ Real.exp b) :
    let T := traceCell f B D α
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ Real.exp (-θ / 2) ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ Real.exp (-θ / 2)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 → |binaryFourier u T L| ≤ 1 - lam / 4) ∧
        (∀ k : ℕ, (∑ L : Module.Dual (ZMod 2) W, |binaryFourier u T L| ^ (2 * 2 ^ k)) ≤
          Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card W) + (b + 120000) / lam)) := by
  let ε := (Fintype.card D : ℝ) * (Real.exp (-θ) + e)
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  obtain ⟨_, hhalf, hratio⟩ := trace_small_error_absorption θ (Fintype.card D) e hθ (by positivity) hdim he₀ heθ
  have hε₁ : ε < 1 := by linarith only [hhalf]
  have hlinear : ∀ L ≠ 0, |binaryFourier f X L| ≤ 1 - lam := fun L hL =>
    (hgap L hL).trans (binary_spectral_gap_linear lam hlam.le hlam₁)
  have hnumerical : 1 - lam + e + 2 * ε < 1 := by
    change (Fintype.card D : ℝ) * (Real.exp (-θ) + e) ≤ lam / 16 at herror
    change 1 - lam + e + 2 * ((Fintype.card D : ℝ) * (Real.exp (-θ) + e)) < 1
    linarith only [hlam, helam, herror]
  obtain ⟨v₀, hv₀, hmass, hhull, hout, u, hu, hugap⟩ :=
    protected_bank_traceCell_structure f X B hB D S hD hS α (1 - lam) (Real.exp (-θ)) e
      (by linarith only [hlam₁]) (Real.exp_pos _).le he₀ happrox hlinear hsmall hnumerical
  have hεratio : ε ≤ ε / (1 - ε) := by
    apply (le_div_iff₀ (by linarith only [hε₁] : 0 < 1 - ε)).mpr
    nlinarith only [sq_nonneg ε]
  refine ⟨v₀, hv₀, hmass.trans (hεratio.trans hratio), hhull, ?_, u, hu, ?_, ?_⟩
  · intro L hL
    exact (hout L hL).trans hratio
  · intro L hL
    exact (hugap L hL).trans (trace_gap_linear_absorption lam e ε hlam.le hlam₁ helam hε₀ herror)
  · intro k
    exact traceCell_translated_even_moment f B hB D α ε M lam b hε₁ hM hlam hlam₁ hb
      hmass hbank hbudget (f v₀) u hu k

end BinaryAdjacencyRank
