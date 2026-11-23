module

public import BinaryAdjacencyRank.UniformGraphBanks
public import BinaryAdjacencyRank.SpectrumMonotonicity

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The uniform graph/bank constants may be enlarged once, before graph
and rank-factor quantifiers, to satisfy the finite trace error budgets. -/
theorem exists_uniform_graph_fourier_banks_large_constant (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 16 ≤ C₁ ∧ 0 < z₀ ∧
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
  obtain ⟨c₁, C₁, z₀, hc₁, hC₁, hz₀, hsetup⟩ :=
    exists_uniform_graph_fourier_banks a₀ c₀ κ hc₀ hc₀small hκ hκ₁
  let C₂ := max C₁ 16
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨c₁, C₂, z₀, hc₁, hC₂, le_max_right _ _, hz₀, ?_⟩
  intro N instN G F hz hF hcubic hrank C instC instNE hP
  obtain ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, hsmall, B, hsub, hdisj, hcover, hbank⟩ :=
    hsetup N G F hz hF hcubic hrank hP
  have hzpos : 0 < Real.log N := hz₀.trans_le hz
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hthreshold :
      Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))) ≤
      Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₂ * F ^ 2))) := by
    have hh : -C₂ * F ^ 2 ≤ -C₁ * F ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (le_max_left C₁ 16) (sq_nonneg F)
      dsimp [C₂]
      linarith only [hm]
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
      (mul_nonneg (div_pos hc₀ hFpos).le hzpos.le)
    exact Real.exp_le_exp.mpr (by linarith only [he])
  refine ⟨X, a, ha, hX, hsize, hsat, hdim, hmass, hgap, hmult, ?_, B, hsub, hdisj, hcover, hbank⟩
  have hn := Finset.card_le_card
    (binarySpectrum_antitone_threshold (recenteredLabels (vertexLabel G) X a ha) X _ _ hthreshold)
  have hr : ((binarySpectrum (recenteredLabels (vertexLabel G) X a ha) X
      (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₂ * F ^ 2))))).card : ℝ) ≤
      (binarySpectrum (recenteredLabels (vertexLabel G) X a ha) X
        (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))))).card := by
    exact_mod_cast hn
  exact hr.trans hsmall

end BinaryAdjacencyRank
