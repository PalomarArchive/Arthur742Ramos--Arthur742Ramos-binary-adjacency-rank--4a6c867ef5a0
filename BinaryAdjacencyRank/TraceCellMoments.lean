module

public import BinaryAdjacencyRank.TraceCellMassTransfer
public import BinaryAdjacencyRank.PhysicalConvolutionMoments

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Quantitative dyadic Fourier moments for the actual translated law of
a physical trace cell. The bank affine-mass and cell-conditioning budgets
are the only concentration inputs; weighted flattening is proved. -/
theorem traceCell_translated_even_moment {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (α : Module.Dual (ZMod 2) D) (ε M lam b : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f B D α).card / B.card - 1| ≤ ε)
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - ε) * M ≤ Real.exp b)
    (a₀ : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f B D α, (u v : E) = f v - a₀) (k : ℕ) :
    (∑ L : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier u (traceCell f B D α) L| ^ (2 * 2 ^ k)) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card D.dualCoannihilator) +
        (b + 120000) / lam) := by
  have hT := traceCell_nonempty_of_mass_error f B D α ε hε hmass
  apply physical_even_moment_of_coset_mass u (traceCell f B D α) hT lam b hlam hlam₁ hb _ k
  intro H a
  have h := traceCell_translated_law_coset_mass f B hB D α ε M lam b hε hM hmass hbank hbudget a₀ u hu H a
  rw [physicalBinaryLaw_event_mass] at h
  exact h

end BinaryAdjacencyRank
