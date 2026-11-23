module
public import BinaryAdjacencyRank.UniformCanonicalDegreeTails
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.SourceSmallBlockDegreeBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Every permitted actual neighborhood has both the full-scale and
block-scale source degree bounds with their explicit polynomial failures. -/
theorem eventually_uniform_canonical_concrete_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
      (Fintype.card I:ℝ) ≤ 3*r →
      let deviation := fun x : canonicalReferenceConfigurations data =>
        |(∑ i, if G.Adj (x (p (.inl ()))).val (x (p (.inr i))).val then (1:ℝ) else 0)-
          (Fintype.card I:ℝ)/2|
      (∑ x, if 17*Real.sqrt (r*Real.log r) ≤ deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-20*Real.log r) ∧
      (∑ x, if 9*Real.sqrt ((Fintype.card I:ℝ)*Real.log r) ≤ deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-10*Real.log r) := by
  filter_upwards [eventually_uniform_canonical_degree_tails c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_source_reference_error_scales] with r htails herrors
  intro N instN G F scales pattern data hrank hreg I instI instDI instNE p hp hcard
  classical
  dsimp only
  let δ := Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2
  let η := Real.exp (-Real.log N/4)
  let ρ := 4*Real.exp (-20*Real.log r)
  let dev := fun x : canonicalReferenceConfigurations data =>
    |(∑ i, if G.Adj (x (p (.inl ()))).val (x (p (.inr i))).val then (1:ℝ) else 0)-(Fintype.card I:ℝ)/2|
  obtain ⟨hL,hδ,hη,hρ⟩ := herrors _ _ scales.fourier_lower scales.z_lower_power
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
    dsimp only [canonicalReferenceLaw]
    split_ifs <;> positivity
  have hbound (ε : ℝ) (hε : 0 ≤ ε) :
      (∑ x, if ε+(Fintype.card I:ℝ)*δ ≤ dev x then canonicalReferenceLaw data x else 0) ≤
        2*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
    have hh := htails N G F scales pattern data hrank hreg p hp ε hε
    have hscale : (1+ρ)*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) ≤
        2*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hρ]) (by dsimp only [η]; positivity)
    exact hh.trans hscale
  have hbig := source_degree_tail_budget r δ η (Fintype.card I) scales.r_pos scales.log_r_ge_one
    Fintype.card_pos hcard hδ₀ hδ hη
  have hsmall := source_small_block_degree_tail_budget r δ η (Fintype.card I)
    scales.r_pos scales.log_r_ge_one Fintype.card_pos hcard hδ₀ hδ hη
  constructor
  · have hmono := finite_weighted_event_mass_mono (canonicalReferenceLaw data) hν
      (fun x => 17*Real.sqrt (r*Real.log r) ≤ dev x)
      (fun x => 16*Real.sqrt (r*Real.log r)+(Fintype.card I:ℝ)*δ ≤ dev x)
      (fun x hx => hbig.1.trans hx)
    exact hmono.trans ((hbound _ (by positivity)).trans hbig.2.1)
  · have hmono := finite_weighted_event_mass_mono (canonicalReferenceLaw data) hν
      (fun x => 9*Real.sqrt ((Fintype.card I:ℝ)*Real.log r) ≤ dev x)
      (fun x => 8*Real.sqrt ((Fintype.card I:ℝ)*Real.log r)+(Fintype.card I:ℝ)*δ ≤ dev x)
      (fun x hx => hsmall.1.trans hx)
    exact hmono.trans ((hbound _ (by positivity)).trans hsmall.2)
end BinaryAdjacencyRank
