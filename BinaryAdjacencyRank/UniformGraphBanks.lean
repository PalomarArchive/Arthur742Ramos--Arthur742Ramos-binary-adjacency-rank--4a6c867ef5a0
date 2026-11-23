module

public import BinaryAdjacencyRank.UniformGraphSpectrum
public import BinaryAdjacencyRank.UniformFourierBanks

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The canonical graph spectrum setup and disjoint Fourier banks on the
same physical reservoir, with all constants and the threshold chosen before
the graph, rank factor and polynomially bounded bank index type. -/
theorem exists_uniform_graph_fourier_banks (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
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
            ((binarySpectrum u X (Real.exp (-θ))).card : ℝ) ≤ Real.exp (κ * Real.log N) ∧
            ∃ B : C → Finset (Fin N),
              (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
              (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
              (∀ i, (B i).Nonempty ∧
                |((B i).card : ℝ) - X.card / Fintype.card C| ≤
                  (Real.exp (-Real.log N / 10) / 4) * X.card / Fintype.card C ∧
                (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
                ∀ L : Module.Dual (ZMod 2) U,
                  |binaryFourier u (B i) L - binaryFourier u X L| ≤ Real.exp (-Real.log N / 10)))) := by
  obtain ⟨c₁, C₁, ZS, hc₁, hC₁, hZS, hSpectrum⟩ :=
    exists_uniform_graph_small_spectrum c₀ κ hc₀ hc₀small hκ hκ₁
  obtain ⟨ZB, hZB, hBanks⟩ := exists_uniform_fourier_banks a₀
  refine ⟨c₁, C₁, max ZS ZB, hc₁, hC₁, lt_of_lt_of_le hZS (le_max_left _ _), ?_⟩
  intro N instN G F hz hF hcubic hrank C instC instNE hP
  obtain ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, hsmall⟩ :=
    hSpectrum N G F ((le_max_left ZS ZB).trans hz) hF hcubic hrank
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  have hdimR : (Module.finrank (ZMod 2) U : ℝ) ≤ Real.log N * F := by
    exact (by exact_mod_cast hdim : (Module.finrank (ZMod 2) U : ℝ) ≤ binaryRank G).trans hrank
  obtain ⟨B, hsub, hdisj, hcover, hbank⟩ := hBanks (Real.log N) F
    ((le_max_right ZS ZB).trans hz) hF hcubic u X hX hsize hP hdimR
  exact ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, hsmall,
    B, hsub, hdisj, hcover, hbank⟩

end BinaryAdjacencyRank
