module

public import BinaryAdjacencyRank.UniformCanonicalReserve
public import BinaryAdjacencyRank.UniformGraphBanksLargeConstant

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- One graph setup retains all mass, gap, spectrum and bank data while
supporting every prescribed reserve graph of
order at most z^(9/10), with protected independent rows and physical banks.
The absolute constants and the threshold precede N, G, F and the bank type. -/
theorem exists_uniform_graph_construction_setup (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ z₀ : ℝ, 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F → (reg G : ℝ) ≤ (Real.log N) ^ 2 →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
        ∃ (X : Finset (Fin N)) (a : LabelSpace G)
          (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
          X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
          (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
           let u := recenteredLabels (vertexLabel G) X a ha
           let S := binarySpectrum u X
             (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))))
           Module.finrank (ZMod 2) U ≤ binaryRank G ∧
           (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
             j+Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
             ((X.filter (fun v => u v ∈ Q)).card : ℝ)/X.card ≤ Real.exp (-(c₀/F)*j)) ∧
           (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
             |binaryFourier u X L| ≤ 2*Real.exp (-(c₀/F))-1) ∧
           (∀ L : Module.Dual (ZMod 2) U,
             (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2*reg G) ∧
           (S.card : ℝ) ≤ Real.exp (κ*Real.log N) ∧
           ∃ B : C → Finset (Fin N),
             (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
             (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
             (∀ i, (B i).Nonempty ∧
               |((B i).card : ℝ)-X.card/Fintype.card C| ≤
                 (Real.exp (-Real.log N/10)/4)*X.card/Fintype.card C ∧
               (X.card : ℝ) ≤ 2*Fintype.card C*(B i).card ∧
               ∀ L : Module.Dual (ZMod 2) U,
                 |binaryFourier u (B i) L-binaryFourier u X L| ≤ Real.exp (-Real.log N/10)) ∧
             ∀ (n : ℕ), (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log (Real.log N)) →
             ∀ (ρ : Fin n → C) (H : SimpleGraph (Fin n)),
             ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ B (ρ i)) ∧
               LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
               IsProtected (Submodule.span (ZMod 2)
                 (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
               (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)) := by
  obtain ⟨c₁, C₁, ZS, _, _, hC₁, hZS, hsetup⟩ :=
    exists_uniform_graph_fourier_banks_large_constant a₀ c₀ κ
      hc₀ hc₀small hκ (by linarith only [hκsmall])
  obtain ⟨ZR, hZR⟩ := eventually_atTop.mp
    (eventually_uniform_canonical_reserve a₀ c₀ C₁ hc₀ hc₀small hC₁)
  refine ⟨C₁, max ZS ZR, hC₁, lt_of_lt_of_le hZS (le_max_left _ _), ?_⟩
  intro N instN G F hz hF hcubic hrank hreg C instC instNE hP
  obtain ⟨X, a, ha, hX, hsize, _, hdim, hmass, hgap, hmult, hspectrum, B, hsub, hdisj, hcover, hbank⟩ :=
    hsetup N G F ((le_max_left ZS ZR).trans hz) hF hcubic hrank hP
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  let θ := c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2)
  let S := binarySpectrum u X (Real.exp (-θ))
  have hzpos : 0 < Real.log N := hZS.trans_le ((le_max_left ZS ZR).trans hz)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hS : 0 ∈ S := zero_mem_binarySpectrum u X hX (Real.exp (-θ))
    (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -θ ≤ 0 by linarith only [hθ]))
  have hsmall : ∀ L ∉ S, |binaryFourier u X L| ≤ Real.exp (-θ) := by
    intro L hL
    exact (lt_of_not_ge (fun h => hL ((mem_binarySpectrum u X (Real.exp (-θ)) L).mpr h))).le
  have hspectrum' : (S.card : ℝ) ≤ Real.exp (Real.log N/10) := by
    apply hspectrum.trans (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_right hκsmall hzpos.le
    nlinarith only [hh]
  refine ⟨X,a,ha,hX,hsize,hdim,hmass,hgap,hmult,hspectrum,B,hsub,hdisj,hcover,hbank,?_⟩
  intro n hn ρ H
  let banks : ℕ → Finset (Fin N) := fun k => if hk : k < n then B (ρ ⟨k, hk⟩) else ∅
  have hsub' : ∀ k < n, banks k ⊆ X := by
    intro k hk
    simpa only [banks, dif_pos hk] using hsub (ρ ⟨k, hk⟩)
  have hbank' : ∀ k < n, (banks k).Nonempty := by
    intro k hk
    simpa only [banks, dif_pos hk] using (hbank (ρ ⟨k, hk⟩)).1
  have hsize' : ∀ k < n, Real.exp ((9 / 10 : ℝ) * Real.log N) ≤
      2 * (Fintype.card C : ℝ) * (banks k).card := by
    intro k hk
    simpa only [banks, dif_pos hk] using hsize.trans (hbank (ρ ⟨k, hk⟩)).2.2.1
  have happrox' : ∀ k < n, ∀ L,
      |binaryFourier u (banks k) L - binaryFourier u X L| ≤ Real.exp (-Real.log N / 10) := by
    intro k hk L
    simpa only [banks, dif_pos hk] using (hbank (ρ ⟨k, hk⟩)).2.2.2 L
  obtain ⟨v, hv, hvmem, hli, hprot, hedge⟩ :=
    hZR (Real.log N) ((le_max_right ZS ZR).trans hz) F hF hcubic N G hreg X a ha
      S hS (by simpa only [one_div_mul_eq_div] using hspectrum') hsmall (Fintype.card C)
      (by exact_mod_cast Fintype.card_pos) hP banks n H hn hsub' hbank' hsize' happrox'
  refine ⟨v, hv, ?_, hli, hprot, hedge⟩
  intro i
  simpa only [banks, dif_pos i.isLt] using hvmem i

end BinaryAdjacencyRank
