module
public import BinaryAdjacencyRank.CanonicalAmbientMarginals
public import BinaryAdjacencyRank.DependentStarDensity
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Actual center-and-neighbor marginals have their ambient physical bank
product density, uniformly over every allowed exposure in one reference law. -/
theorem eventually_uniform_canonical_ambient_star_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {I : Type} [Fintype I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
    ∀ xy : Fin N × (I → Fin N),
      let product := (if xy.1 ∈ canonicalMainCell data (p (.inl ())) then
        (1:ℝ)/(canonicalMainCell data (p (.inl ()))).card else 0)*
        ∏ i, if xy.2 i ∈ canonicalMainCell data (p (.inr i)) then
          (1:ℝ)/(canonicalMainCell data (p (.inr i))).card else 0
      (1-4*Real.exp (-20*Real.log r))*product ≤
        (∑ x, if ((x (p (.inl ()))).val,fun i => (x (p (.inr i))).val)=xy then
          canonicalReferenceLaw data x else 0) ∧
      (∑ x, if ((x (p (.inl ()))).val,fun i => (x (p (.inr i))).val)=xy then
          canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*product := by
  filter_upwards [eventually_uniform_canonical_ambient_marginals c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ]
    with r href
  intro N instN G F scales pattern data hrank I instI p hp
  have hh := dependent_star_density_of_coordinate_marginal
    (fun a y => if y ∈ canonicalMainCell data (p a) then
      (1:ℝ)/(canonicalMainCell data (p a)).card else 0)
    (canonicalReferenceLaw data) (fun x a => (x (p a)).val) (4*Real.exp (-20*Real.log r))
    (by
      intro ω
      convert href N G F scales pattern data hrank p hp ω using 1 <;> congr!)
  intro xy
  convert hh xy using 1 <;> congr!
end BinaryAdjacencyRank
