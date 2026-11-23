module

public import BinaryAdjacencyRank.TraceCellStructure
public import BinaryAdjacencyRank.BankFourierTransfer

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Fourier approximation of a bank and protection suffice for all finite
trace-cell conclusions in the first half of Lemma 3. The explicit budget
includes both the original spectral threshold and the sampling error. -/
theorem protected_bank_traceCell_structure {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ η e : ℝ) (hγ : 0 ≤ γ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (happrox : ∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ e)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ γ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ η)
    (hbudget : γ + e + 2 * ((Fintype.card D : ℝ) * (η + e)) < 1) :
    let T := traceCell f B D α
    let ε := (Fintype.card D : ℝ) * (η + e)
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ ε ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ ε / (1 - ε)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
          |binaryFourier u T L| ≤ (γ + e + ε) / (1 - ε)) := by
  obtain ⟨hgapB, hsmallB⟩ := bank_fourier_bounds_transfer f X B S γ η e happrox hgap hsmall
  exact protected_traceCell_structure f B hB D S hD hS α (γ + e) (η + e)
    (add_nonneg hγ he) (add_nonneg hη he) hgapB hsmallB hbudget

end BinaryAdjacencyRank
