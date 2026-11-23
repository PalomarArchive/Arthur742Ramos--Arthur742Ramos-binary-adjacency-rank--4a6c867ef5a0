module

public import BinaryAdjacencyRank.TraceMultiplicity
public import BinaryAdjacencyRank.SpectrumLogBound

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The graph's canonical setup with full recentered affine mass and the
literal small-spectrum conclusion under its explicit finite numerical budget.
Every physical graph vertex and its multiplicity are retained. -/
theorem exists_graph_recentered_spectrum_setup {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) (lam : ℝ) (hlam : 0 < lam)
    (hpenalty : lam * (binaryRank G : ℝ) ≤ Real.log N / 10) :
    ∃ (X : Finset (Fin N)) (a : LabelSpace G)
      (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
      X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
      (∀ v : Fin N, vertexLabel G v ∈
        affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
      (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
       let u := recenteredLabels (vertexLabel G) X a ha
       Module.finrank (ZMod 2) U ≤ binaryRank G ∧
       (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
         j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
         ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) ∧
       (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
         |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1) ∧
       (∀ L : Module.Dual (ZMod 2) U,
         (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2 * reg G) ∧
       (∀ (η K κ : ℝ), 0 < η → η ≤ 1 → 1 < K →
         dualityLogLoss η (binaryRank G) K (dualityStage (binaryRank G) K) *
           (1 + Real.log 2 / lam) ≤ κ * Real.log N →
         ((binarySpectrum u X η).card : ℝ) ≤ Real.exp (κ * Real.log N))) := by
  obtain ⟨X, a, ha, hX, hsize, hsat, hmass, hgap, hmult⟩ :=
    exists_graph_trace_setup G lam hlam.le hpenalty
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  have hu (v : Fin N) (hv : v ∈ X) : (u v : LabelSpace G) = vertexLabel G v - a := by
    simp [u, recenteredLabels, hv]
  have hmassU (Q : AffineSubspace (ZMod 2) U) (j : ℕ)
      (hj : j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U) :
      ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j) :=
    affine_mass_on_recentered_subspace (vertexLabel G) X lam U a u hu hmass Q j hj
  have hdim : Module.finrank (ZMod 2) U ≤ binaryRank G := by
    change labelAffineDimension (vertexLabel G) X ≤ binaryRank G
    simpa only [labelSpace_finrank] using labelAffineDimension_le (vertexLabel G) X
  refine ⟨X, a, ha, hX, hsize, hsat, hdim, hmassU, hgap, hmult, ?_⟩
  intro η K κ hη₀ hη₁ hK hbudget
  exact binarySpectrum_card_le_exp_budget u X hX lam hlam hmassU (binaryRank G) hdim
    η hη₀ hη₁ K hK κ (Real.log N) hbudget

end BinaryAdjacencyRank
