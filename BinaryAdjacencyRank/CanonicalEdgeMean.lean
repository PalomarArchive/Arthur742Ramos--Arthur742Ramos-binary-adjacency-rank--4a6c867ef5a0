module
public import BinaryAdjacencyRank.CanonicalAmbientMarginals
public import BinaryAdjacencyRank.CoordinateDensityEquiv
public import BinaryAdjacencyRank.UniformCanonicalNeighborMeans
public import BinaryAdjacencyRank.UniformCanonicalSpectralExceptions
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.GlobalReferenceCovariance
public import BinaryAdjacencyRank.FiniteEdgeCovariances
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Every nonloop actual main-edge mean is within the common source
inverse-power error of one half in the constructed physical reference law. -/
theorem eventually_canonical_edge_mean (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ a b : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell), a ≠ b →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))-1/2| ≤
        6*Real.exp (-20*Real.log r) := by
  filter_upwards [eventually_uniform_canonical_ambient_marginals c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_neighbor_means c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_spectral_exceptions c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_source_reference_error_scales,eventually_ge_atTop (16:ℝ)]
    with r hcoords hmeans hrare herrors hr16
  intro N instN G F scales pattern data hrank hreg a b hab
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let U := canonicalBankDirection G data.X
  let D := canonicalReserveSpan G data.X data.reserve
  letI : Finite (Module.Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype D.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D.dualCoannihilator) := Fintype.ofFinite _
  have hDcard : Module.finrank (ZMod 2) D=Fintype.card pattern.Q := finrank_span_eq_card data.reserve_independent
  have hcost₀ : 0 ≤ r*Real.log r/Real.log N :=
    div_nonneg (mul_nonneg scales.r_pos.le (zero_le_one.trans scales.log_r_ge_one)) (zero_le_one.trans scales.z_ge_one)
  have hDdim : (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) := by
    rw [hDcard]; linarith only [hcost₀]
  let μ : Main → Fin N → ℝ := fun p y => if y ∈ canonicalMainCell data p then 1/(canonicalMainCell data p).card else 0
  have hμ (p y) : 0 ≤ μ p y := by dsimp only [μ]; split_ifs <;> positivity
  have hmass (p) : ∑ y, μ p y=1 := uniform_bank_mass _ ⟨data.main_base p,data.main_cell p⟩
  let bad : Fin N → Prop := fun y => traceLinearForm G U y ∈ (D:Set _).toFinset+data.S
  let δ := Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2
  let η := Real.exp (-Real.log N/4)
  let ρ := 4*Real.exp (-20*Real.log r)
  obtain ⟨hL,hδ,hη,hρ⟩ := herrors _ _ scales.fourier_lower scales.z_lower_power
  let edge : Fin N → Fin N → ℝ := fun x y => if G.Adj x y then 1 else 0
  have hedge (x y) : 0 ≤ edge x y ∧ edge x y ≤ 1 := by dsimp only [edge]; split_ifs <;> norm_num
  let m : Fin N → ℝ := fun x => ∑ y, μ b y*edge x y
  have hm (x) : 0 ≤ m x ∧ m x ≤ 1 := finite_unit_interval_mean_bounds (μ b) (hμ b) (hmass b) (edge x) (hedge x)
  have hbad : (∑ y, if bad y then μ a y else 0) ≤ η :=
    hrare N G F scales pattern data hrank hreg D hDdim data.reserve_protected (.inl a) (data.α a)
  have hmean (x : Fin N) (hx : ¬bad x) : |m x-1/2| ≤ δ := by
    have heq : m x=(((canonicalMainCell data b).filter (fun y => G.Adj x y)).card:ℝ)/(canonicalMainCell data b).card := by
      dsimp only [m,edge]
      simp only [mul_ite,mul_one,mul_zero]
      exact uniform_bank_event_mass _ (fun y => G.Adj x y)
    rw [heq]
    exact hmeans N G F scales pattern data hrank D hDdim data.reserve_protected (.inl b) (data.α b) x hx
  have hprodmean := finite_mean_error_off_exception (μ a) m (hμ a) (hmass a) bad (1/2) 1 δ η
    (by norm_num) (by dsimp only [δ]; positivity)
    (fun x => abs_le.mpr ⟨by linarith only [(hm x).1],by linarith only [(hm x).2]⟩) hmean hbad
  let f : Fin 2 → Main := ![a,b]
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact False.elim (hab hh) | exact False.elim (hab hh.symm)
  let p : Fin 2 ↪ Main := ⟨f,hf⟩
  have hfull : r < ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) :=
    scales.ordinary_large.trans_le (by exact_mod_cast Nat.le_add_left (scales.g*scales.ell) (scales.g*scales.m))
  have hp : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Fin 2) := by
    have hh : scales.ell+2 ≤ scales.g*scales.m+scales.g*scales.ell := by
      exact_mod_cast (show (scales.ell:ℝ)+2 ≤ ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) by
        linarith only [scales.group_upper,hfull,hr16])
    simp only [Fintype.card_fin]
    omega
  let A := Fin N × Fin N
  let expose : canonicalReferenceConfigurations data → A := fun x => ((x a).val,(x b).val)
  let μprod : A → ℝ := fun xy => μ a xy.1*μ b xy.2
  have hprodmass : ∑ xy, μprod xy=1 := by
    change (∑ xy : Fin N × Fin N, μ a xy.1*μ b xy.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hmass,mul_one]
  have hdensity (xy : A) : |(∑ x, if expose x=xy then canonicalReferenceLaw data x else 0)-μprod xy| ≤ ρ*μprod xy := by
    let e : (Fin 2 → Fin N) ≃ A := {
      toFun := fun v => (v 0,v 1)
      invFun := fun xy => ![xy.1,xy.2]
      left_inv := by intro v; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨x,y⟩; rfl }
    have hh := finite_coordinate_density_equiv (fun i => μ (p i)) (canonicalReferenceLaw data)
      (fun x i => (x (p i)).val) ρ (by
        intro ω
        convert hcoords N G F scales pattern data hrank p hp ω using 1 <;> congr!) e xy
    have he (x : canonicalReferenceConfigurations data) : e (fun i => (x (p i)).val)=expose x := rfl
    have hw : (∏ i : Fin 2, μ (p i) (e.symm xy i))=μprod xy := by
      simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
      change μ a xy.1*(μ b xy.2*1)=μprod xy
      dsimp only [μprod]
      ring
    simpa only [he,hw] using hh
  let obs : A → ℝ := fun xy => edge xy.1 xy.2
  have hobs (xy : A) : |obs xy| ≤ 1 := by rw [abs_of_nonneg (hedge _ _).1]; exact (hedge _ _).2
  have hproduct : (∑ xy, μprod xy*obs xy)=∑ x, μ a x*m x := by
    change (∑ xy : Fin N × Fin N, μ a xy.1*μ b xy.2*edge xy.1 xy.2)=∑ x, μ a x*(∑ y, μ b y*edge x y)
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have htransfer := finite_expectation_difference_of_density μprod
    (fun xy => ∑ x, if expose x=xy then canonicalReferenceLaw data x else 0) obs hprodmass ρ
    (by intro xy; convert hdensity xy using 1 <;> congr!) hobs
  have htransport := finite_pushforward_expectation (canonicalReferenceLaw data) expose obs
  change |(∑ x, canonicalReferenceLaw data x*obs (expose x))-1/2| ≤ 6*Real.exp (-20*Real.log r)
  rw [htransport]
  have hprodmean' : |(∑ xy, μprod xy*obs xy)-1/2| ≤ δ+η := by rw [hproduct]; simpa only [one_mul] using hprodmean
  have hh := abs_sub_le (∑ xy, (∑ x, if expose x=xy then canonicalReferenceLaw data x else 0)*obs xy)
    (∑ xy, μprod xy*obs xy) (1/2)
  have hbudget : ρ+(δ+η) ≤ 6*Real.exp (-20*Real.log r) := by dsimp only [ρ,δ,η]; linarith only [hδ,hη]
  convert hh.trans ((add_le_add htransfer hprodmean').trans hbudget) using 1 <;> congr!
end BinaryAdjacencyRank
