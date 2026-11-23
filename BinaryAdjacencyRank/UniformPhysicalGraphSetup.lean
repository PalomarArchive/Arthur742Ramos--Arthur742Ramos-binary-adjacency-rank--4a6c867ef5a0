module
public import BinaryAdjacencyRank.UniformGraphConstructionSetup
public import BinaryAdjacencyRank.UniformTraceCellLemma
public import BinaryAdjacencyRank.ProtectedPhysicalReserveSetup
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- One uniform canonical graph setup retains all affine, spectral and
bank data and installs every prescribed reserve with exact main trace cells
in those same banks. The common threshold precedes graph, rank factor,
role types and the prescribed graph. -/
theorem exists_uniform_physical_graph_setup (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ z₀ : ℝ, 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F → (reg G : ℝ) ≤ (Real.log N) ^ 2 →
        ∀ {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty (P ⊕ Q)],
        (Fintype.card (P ⊕ Q) : ℝ) ≤ (Real.log N) ^ a₀ →
        (Fintype.card Q : ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log (Real.log N)) →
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
           ∃ B : (P ⊕ Q) → Finset (Fin N),
             (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
             (∀ v ∈ X, ∃! i : (P ⊕ Q), v ∈ B i) ∧
             (∀ i, (B i).Nonempty ∧
               |((B i).card : ℝ)-X.card/Fintype.card (P ⊕ Q)| ≤
                 (Real.exp (-Real.log N/10)/4)*X.card/Fintype.card (P ⊕ Q) ∧
               (X.card : ℝ) ≤ 2*Fintype.card (P ⊕ Q)*(B i).card ∧
               ∀ L : Module.Dual (ZMod 2) U,
                 |binaryFourier u (B i) L-binaryFourier u X L| ≤ Real.exp (-Real.log N/10)) ∧
             (∀ (n : ℕ), (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log (Real.log N)) →
             ∀ (ρ : Fin n → (P ⊕ Q)) (H : SimpleGraph (Fin n)),
             ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ B (ρ i)) ∧
               LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
               IsProtected (Submodule.span (ZMod 2)
                 (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
               (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)) ∧
             ∀ H : SimpleGraph (P ⊕ Q),
    ∃ v : Q → Fin N, Function.Injective v ∧ (∀ q, v q ∈ B (Sum.inr q)) ∧
      let L := fun q => traceLinearForm G U (v q)
      LinearIndependent (ZMod 2) L ∧ IsProtected (Submodule.span (ZMod 2) (Set.range L)) S ∧
      (∀ q r, G.adjMatrix (ZMod 2) (v q) (v r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) ∧
      ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
      ∃ x₀ : P → Fin N,
        (∀ p, x₀ p ∈ traceCell u (B (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
        (∀ p, x₀ p ∈ B (Sum.inl p)) ∧
        ∀ p x, x ∈ traceCell u (B (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
          ∀ q, G.adjMatrix (ZMod 2) (v q) x=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p)) := by
  obtain ⟨C₁,ZS,hC₁,hZS,hsetup⟩ := exists_uniform_graph_construction_setup a₀ c₀ κ hc₀ hc₀small hκ hκsmall
  obtain ⟨ZT,htrace⟩ := eventually_atTop.mp (eventually_uniform_traceCell_lemma c₀ C₁ hc₀ hc₀small hC₁)
  refine ⟨C₁,max ZS ZT,hC₁,lt_of_lt_of_le hZS (le_max_left _ _),?_⟩
  intro N instN G F hz hF hcubic hrank hreg P Q instP instQ instNonempty hroles hQ
  obtain ⟨X,a,ha,hX,hsize,hdim,hmass,hgap,hmult,hspectrum,B,hsub,hdisj,hcover,hbank,hinstall⟩ :=
    hsetup N G F ((le_max_left ZS ZT).trans hz) hF hcubic hrank hreg hroles
  classical
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  let θ := c₀/F*Real.log N*Real.exp (-C₁*F^2)
  let S := binarySpectrum u X (Real.exp (-θ))
  have hzpos : 0 < Real.log N := hZS.trans_le ((le_max_left ZS ZT).trans hz)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hS : 0 ∈ S := zero_mem_binarySpectrum u X hX (Real.exp (-θ))
    (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -θ ≤ 0 by linarith only [hθ]))
  have hsmall : ∀ L ∉ S, |binaryFourier u X L| ≤ Real.exp (-θ) := by
    intro L hL
    exact (lt_of_not_ge (fun h => hL ((mem_binarySpectrum u X (Real.exp (-θ)) L).mpr h))).le
  have hPcard : (1:ℝ) ≤ Fintype.card (P ⊕ Q) := by exact_mod_cast Fintype.card_pos
  refine ⟨X,a,ha,hX,hsize,hdim,hmass,hgap,hmult,hspectrum,B,hsub,hdisj,hcover,hbank,hinstall,?_⟩
  intro H
  apply exists_protected_physical_reserve_setup G H X a ha B hsub S
    (fun ρ A => hinstall (Fintype.card Q) hQ ρ A)
  intro L hli hprot p α
  let D := Submodule.span (ZMod 2) (Set.range L)
  letI : Finite (Module.Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) U) := Fintype.ofFinite _
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype D.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D.dualCoannihilator) := Fintype.ofFinite _
  have hDdim : (Module.finrank (ZMod 2) D:ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log (Real.log N)) := by
    change (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)):ℝ) ≤ _
    rw [finrank_span_eq_card hli]
    exact hQ
  obtain ⟨v₀,hv₀,_⟩ := htrace (Real.log N) ((le_max_right ZS ZT).trans hz) F hF hcubic u X
    (B (Sum.inl p)) hX (hbank (Sum.inl p)).1 (hsub (Sum.inl p)) (Fintype.card (P ⊕ Q)) hPcard
    (hbank (Sum.inl p)).2.2.1 D hDdim S hprot hS α
    (hbank (Sum.inl p)).2.2.2 hgap hsmall hmass
  exact ⟨v₀,hv₀⟩
end BinaryAdjacencyRank
