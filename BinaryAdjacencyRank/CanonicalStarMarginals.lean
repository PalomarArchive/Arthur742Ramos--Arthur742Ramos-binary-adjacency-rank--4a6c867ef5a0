module
public import BinaryAdjacencyRank.UniformCanonicalReferenceLaw
public import BinaryAdjacencyRank.DependentConfigurationSplit
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Coordinate density bounds factor exactly into the uniform center and
independent positional neighbor laws, for any dependent physical product. -/
theorem uniform_star_density_of_coordinate_marginal {S I : Type*}
    [Fintype S] [Fintype I] [DecidableEq I]
    (X : S → Type*) [∀ s, Fintype (X s)] (ν : (∀ s, X s) → ℝ)
    (p : (Unit ⊕ I) ↪ S) (ρ : ℝ)
    (hpoint : ∀ ω : ∀ a : Unit ⊕ I, X (p a),
      (1-ρ)*(1/(Fintype.card (∀ a : Unit ⊕ I, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+ρ)*(1/(Fintype.card (∀ a : Unit ⊕ I, X (p a)):ℝ))) :
    ∀ xy : X (p (.inl ())) × (∀ i, X (p (.inr i))),
      (1-ρ)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) ≤
        (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ∧
      (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ≤
        (1+ρ)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) := by
  classical
  let A := ∀ a : Unit ⊕ I, X (p a)
  let e : A ≃ X (p (.inl ())) × (∀ i, X (p (.inr i))) :=
    (Equiv.sumPiEquivProdPi (fun a => X (p a))).trans
      (Equiv.prodCongr (Equiv.piUnique (fun u : Unit => X (p (.inl u)))) (Equiv.refl _))
  intro xy
  have hmass : (1/(Fintype.card A:ℝ))=(1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ)) := by
    rw [dependent_uniform_product_factorization,Fintype.prod_sum_type]
    simp only [Fintype.prod_unique]
  have hevent (c : ∀ s, X s) :
      (c (p (.inl ())),fun i => c (p (.inr i)))=xy ↔ (fun a => c (p a))=e.symm xy := by
    change e (fun a => c (p a))=xy ↔ _
    exact e.apply_eq_iff_eq_symm_apply
  have hh := hpoint (e.symm xy)
  simp only [A,Fintype.card_pi,Nat.cast_prod] at hmass
  simp only [Fintype.card_pi,Nat.cast_prod] at hh
  rw [hmass] at hh
  simpa only [hevent] using hh

/-- All center-and-neighbor exposures are actual marginals of the one
canonical physical reference law with a common source error. -/
theorem eventually_uniform_canonical_star_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
    ∀ xy : canonicalMainCell data (p (.inl ())) × (∀ i, canonicalMainCell data (p (.inr i))),
      (1-4*Real.exp (-20*Real.log r))*((1/(Fintype.card (canonicalMainCell data (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (canonicalMainCell data (p (.inr i))):ℝ))) ≤
        (∑ x, if (x (p (.inl ())),fun i => x (p (.inr i)))=xy then canonicalReferenceLaw data x else 0) ∧
      (∑ x, if (x (p (.inl ())),fun i => x (p (.inr i)))=xy then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*((1/(Fintype.card (canonicalMainCell data (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (canonicalMainCell data (p (.inr i))):ℝ))) := by
  filter_upwards [eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ]
    with r href
  intro N instN G F scales pattern data hrank I instI instDI p hp
  have hh := uniform_star_density_of_coordinate_marginal (fun a => ↥(canonicalMainCell data a))
    (canonicalReferenceLaw data) p (4*Real.exp (-20*Real.log r)) (by
      intro ω
      convert (href N G F scales pattern data hrank).2.2 p hp ω using 1 <;> congr!)
  intro xy
  convert hh xy using 1 <;> congr!
end BinaryAdjacencyRank
