module
public import BinaryAdjacencyRank.UniformCanonicalReferenceLaw
public import BinaryAdjacencyRank.UniformSubtypeExposure
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Every allowed physical exposure of the actual canonical reference
law has its product density on ambient vertices, including zero-weight
assignments outside the prescribed trace cells. -/
theorem eventually_uniform_canonical_ambient_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {P : Type} [Fintype P]
      (p : P ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card P →
    ∀ ω : P → Fin N,
      (1-4*Real.exp (-20*Real.log r))*(∏ a, if ω a ∈ canonicalMainCell data (p a) then
        (1:ℝ)/(canonicalMainCell data (p a)).card else 0) ≤
        (∑ x, if (fun a => (x (p a)).val)=ω then canonicalReferenceLaw data x else 0) ∧
      (∑ x, if (fun a => (x (p a)).val)=ω then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(∏ a, if ω a ∈ canonicalMainCell data (p a) then
          (1:ℝ)/(canonicalMainCell data (p a)).card else 0) := by
  filter_upwards [eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ]
    with r href
  intro N instN G F scales pattern data hrank P instP p hp
  apply uniform_subtype_exposure_density (fun a => canonicalMainCell data (p a))
    (canonicalReferenceLaw data) (fun x a => (x (p a)).val) (fun x a => (x (p a)).property)
    (4*Real.exp (-20*Real.log r))
  intro ω
  convert (href N G F scales pattern data hrank).2.2 p hp ω using 1 <;> congr!
end BinaryAdjacencyRank
