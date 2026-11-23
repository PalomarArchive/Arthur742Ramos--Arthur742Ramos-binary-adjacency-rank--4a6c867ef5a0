module

public import BinaryAdjacencyRank.TraceCellHull
public import BinaryAdjacencyRank.TraceCellTranslation

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The trace-cell part of Lemma 3 with finite error hypotheses. It supplies
positive mass, the prescribed full affine hull, small coefficients outside
S+D and a gap on every nontrivial translated character. The bank estimates
are explicit inputs; convolution flattening is not asserted here. -/
theorem protected_traceCell_structure {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ γ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ δ)
    (hbudget : γ + 2 * ((Fintype.card D : ℝ) * δ) < 1) :
    let T := traceCell f X D α
    let ε := (Fintype.card D : ℝ) * δ
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / X.card - 1| ≤ ε ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ ε / (1 - ε)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
          |binaryFourier u T L| ≤ (γ + ε) / (1 - ε)) := by
  let T := traceCell f X D α
  let ε := (Fintype.card D : ℝ) * δ
  let W := D.dualCoannihilator
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hε₁ : ε < 1 := by linarith only [hbudget, hγ]
  have hmass := traceCell_mass_error f X hX D S hD hS α δ hδ hsmall
  have hT := traceCell_nonempty_of_mass_error f X D α ε hε₁ hmass
  obtain ⟨v₀, hv₀⟩ := hT
  have hden : 0 < 1 - ε := by linarith only [hε₁]
  have hstrict : (γ + ε) / (1 - ε) < 1 := (div_lt_one hden).mpr (by linarith only [hbudget])
  have hhull := traceCell_affineSpan_eq f X D α v₀ hv₀ (fun L hL =>
    (traceCell_fourier_gap f X hX D S hD hS α γ δ hγ hδ hgap hsmall hε₁ L hL).trans_lt hstrict)
  have hmem (v : V) (hv : v ∈ T) : f v - f v₀ ∈ W := by
    rw [Submodule.mem_dualCoannihilator]
    intro L hL
    have hvtrace := (mem_traceCell f X D α v).mp hv |>.2
    have h₀trace := (mem_traceCell f X D α v₀).mp hv₀ |>.2
    simp only [map_sub, hvtrace ⟨L, hL⟩, h₀trace ⟨L, hL⟩, sub_self]
  let u : V → W := fun v => if hv : v ∈ T then ⟨f v - f v₀, hmem v hv⟩ else 0
  have hu (v : V) (hv : v ∈ T) : (u v : E) = f v - f v₀ := by simp [u, hv]
  refine ⟨v₀, hv₀, hmass, hhull, ?_, u, hu, ?_⟩
  · intro L hL
    exact traceCell_fourier_small f X hX D S hD hS α δ hδ hsmall hε₁ L hL
  · intro L hL
    exact traceCell_translated_fourier_gap f X hX D S hD hS α γ δ hγ hδ hgap hsmall hε₁
      (f v₀) u hu L hL

end BinaryAdjacencyRank
