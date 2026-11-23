module
public import BinaryAdjacencyRank.CanonicalAmbientStarMarginals
public import BinaryAdjacencyRank.UniformCanonicalNeighborMeans
public import BinaryAdjacencyRank.UniformCanonicalSpectralExceptions
public import BinaryAdjacencyRank.ReferenceDegreeExposure
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Every actual exposed graph neighborhood in the canonical reference
law has its degree tail from the constructed physical cells and spectrum.
Only the exposure size, its unexposed complement and the tail radius remain. -/
theorem eventually_uniform_canonical_degree_tails (c₀ C₁ b κ : ℝ)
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
    ∀ ε : ℝ, 0 ≤ ε →
      (∑ x, if ε+(Fintype.card I:ℝ)*(Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2) ≤
        |(∑ i, if G.Adj (x (p (.inl ()))).val (x (p (.inr i))).val then (1:ℝ) else 0)-
          (Fintype.card I:ℝ)/2| then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(Real.exp (-Real.log N/4)+
          2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  filter_upwards [eventually_uniform_canonical_ambient_star_marginals c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_neighbor_means c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_spectral_exceptions c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ]
    with r hstar hmeans hrare
  intro N instN G F scales pattern data hrank hreg I instI instDI instNE p hp ε hε
  classical
  let U := canonicalBankDirection G data.X
  let D := canonicalReserveSpan G data.X data.reserve
  letI : Finite (Module.Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype D.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D.dualCoannihilator) := Fintype.ofFinite _
  have hDcard : Module.finrank (ZMod 2) D=Fintype.card pattern.Q :=
    finrank_span_eq_card data.reserve_independent
  have hcost₀ : 0 ≤ r*Real.log r/Real.log N :=
    div_nonneg (mul_nonneg scales.r_pos.le (zero_le_one.trans scales.log_r_ge_one))
      (zero_le_one.trans scales.z_ge_one)
  have hDdim : (Module.finrank (ZMod 2) D:ℝ) ≤
      Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) := by rw [hDcard]; linarith only [hcost₀]
  let μ₀ : Fin N → ℝ := fun y => if y ∈ canonicalMainCell data (p (.inl ())) then
    1/(canonicalMainCell data (p (.inl ()))).card else 0
  let μ : I → Fin N → ℝ := fun i y => if y ∈ canonicalMainCell data (p (.inr i)) then
    1/(canonicalMainCell data (p (.inr i))).card else 0
  let edge : Fin N → I → Fin N → ℝ := fun x _ y => if G.Adj x y then 1 else 0
  let bad : Fin N → Prop := fun y => traceLinearForm G U y ∈ (D:Set _).toFinset+data.S
  let expose : canonicalReferenceConfigurations data → Fin N × (I → Fin N) :=
    fun x => ((x (p (.inl ()))).val,fun i => (x (p (.inr i))).val)
  have hμ₀ (y) : 0 ≤ μ₀ y := by dsimp only [μ₀]; split_ifs <;> positivity
  have hmass₀ : ∑ y, μ₀ y=1 := uniform_bank_mass _ ⟨data.main_base _,data.main_cell _⟩
  have hμ (i) (y) : 0 ≤ μ i y := by dsimp only [μ]; split_ifs <;> positivity
  have hmass (i) : ∑ y, μ i y=1 := uniform_bank_mass _ ⟨data.main_base _,data.main_cell _⟩
  have hedge (x i y) : 0 ≤ edge x i y ∧ edge x i y ≤ 1 := by dsimp only [edge]; split_ifs <;> norm_num
  have hbad : (∑ y, if bad y then μ₀ y else 0) ≤ Real.exp (-Real.log N/4) :=
    hrare N G F scales pattern data hrank hreg D hDdim data.reserve_protected
      (.inl (p (.inl ()))) (data.α (p (.inl ())))
  have hmean (x) (hx : ¬bad x) (i) : |(∑ y, μ i y*edge x i y)-1/2| ≤
      Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2 := by
    have heq : (∑ y, μ i y*edge x i y)=
        (((canonicalMainCell data (p (.inr i))).filter (fun y => G.Adj x y)).card:ℝ)/
          (canonicalMainCell data (p (.inr i))).card := by
      dsimp only [edge]
      simp only [mul_ite,mul_one,mul_zero]
      exact uniform_bank_event_mass _ (fun y => G.Adj x y)
    rw [heq]
    exact hmeans N G F scales pattern data hrank D hDdim data.reserve_protected
      (.inl (p (.inr i))) (data.α (p (.inr i))) x hx
  have hdensity (xy) : (∑ x, if expose x=xy then canonicalReferenceLaw data x else 0) ≤
      (1+4*Real.exp (-20*Real.log r))*(μ₀ xy.1*∏ i, μ i (xy.2 i)) :=
    (hstar N G F scales pattern data hrank p hp xy).2
  have hh := reference_exposed_degree_tail (canonicalReferenceLaw data) expose μ₀ hμ₀ hmass₀ μ hμ hmass
    edge hedge bad (Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2) ε
    (Real.exp (-Real.log N/4)) (1+4*Real.exp (-20*Real.log r)) (by positivity) hε
    (by positivity) hbad hmean (by
      intro xy
      convert hdensity xy using 1 <;> congr!)
  exact hh
end BinaryAdjacencyRank
