module

public import BinaryAdjacencyRank.GraphSpectrumSetup
public import BinaryAdjacencyRank.UniformSpectrumBudget

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Uniform graph form of (2.2)-(2.4). The constants and logarithmic order
threshold precede the graph and rank-factor quantifiers. One choice works
simultaneously for every F in the cubic regime. This includes the actual
recentered law, its spectral gap and the physical trace multiplicity bound. -/
theorem exists_uniform_graph_small_spectrum (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F →
        (let lam := c₀ / F
         let θ := lam * Real.log N * Real.exp (-C₁ * F ^ 2)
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
            ((binarySpectrum u X (Real.exp (-θ))).card : ℝ) ≤ Real.exp (κ * Real.log N))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hevent⟩ := exists_uniform_spectrum_budget c₀ κ hc₀
    (by linarith only [hc₀small]) hκ hκ₁
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hevent
  refine ⟨c₁, C₁, max 1 Z, hc₁, hC₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N inst G F hz₀ hF hcubic hrank
  let z := Real.log N
  let lam := c₀ / F
  let θ := lam * z * Real.exp (-C₁ * F ^ 2)
  let η := Real.exp (-θ)
  let K := Real.exp (c₁ * lam * z)
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz₀)
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < lam := div_pos hc₀ hFpos
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hη₁ : η ≤ 1 := by
    change Real.exp (-θ) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [hθ])
  have hK : 1 < K := by
    change 1 < Real.exp (c₁ * lam * z)
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hpenalty : lam * (binaryRank G : ℝ) ≤ Real.log N / 10 := by
    calc
      _ ≤ (c₀ / F) * (z * F) := mul_le_mul_of_nonneg_left hrank hlam.le
      _ = c₀ * z := by field_simp
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hc₀small hz.le
        linarith only [hh]
  obtain ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, hspectrum⟩ :=
    exists_graph_recentered_spectrum_setup G lam hlam hpenalty
  have hbudget := hZ z ((le_max_right 1 Z).trans hz₀) F (binaryRank G) hF hcubic hrank
  refine ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, ?_⟩
  exact hspectrum η K κ (Real.exp_pos _) hη₁ hK hbudget

end BinaryAdjacencyRank
