module
public import BinaryAdjacencyRank.CanonicalAmbientMarginals
public import BinaryAdjacencyRank.CoordinateDensityEquiv
public import BinaryAdjacencyRank.UniformCanonicalNeighborMeans
public import BinaryAdjacencyRank.UniformCanonicalSpectralExceptions
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.SourceReferenceCovarianceBudget
public import BinaryAdjacencyRank.GlobalReferenceCovariance
public import BinaryAdjacencyRank.ReferenceEdgeCovariances
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Distinct actual edges sharing a main role have the source covariance
bound under the one constructed canonical zero-sum reference law. -/
theorem eventually_canonical_shared_edge_covariance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ a b c : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell),
      a ≠ b → a ≠ c → b ≠ c →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0)*
          (if G.Adj (x a).val (x c).val then 1 else 0))-
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))*
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x c).val then 1 else 0))| ≤ 1/r^6 := by
  filter_upwards [eventually_uniform_canonical_ambient_marginals c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_neighbor_means c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_spectral_exceptions c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_source_reference_error_scales,eventually_ge_atTop (16:ℝ)]
    with r hstar hmeans hrare href herrors hr16
  intro N instN G F scales pattern data hrank hreg a b c hab hac hbc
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
  have hbad : (∑ y, if bad y then μ a y else 0) ≤ η :=
    hrare N G F scales pattern data hrank hreg D hDdim data.reserve_protected (.inl a) (data.α a)
  have hmean (p : Main) (x : Fin N) (hx : ¬bad x) :
      |(∑ y, μ p y*(if G.Adj x y then (1:ℝ) else 0))-1/2| ≤ δ := by
    have heq : (∑ y, μ p y*(if G.Adj x y then (1:ℝ) else 0))=
        (((canonicalMainCell data p).filter (fun y => G.Adj x y)).card:ℝ)/(canonicalMainCell data p).card := by
      simp only [mul_ite,mul_one,mul_zero]
      exact uniform_bank_event_mass _ (fun y => G.Adj x y)
    rw [heq]
    exact hmeans N G F scales pattern data hrank D hDdim data.reserve_protected (.inl p) (data.α p) x hx
  let edge : Fin N → Fin N → ℝ := fun x y => if G.Adj x y then 1 else 0
  have hedge (x y) : 0 ≤ edge x y ∧ edge x y ≤ 1 := by dsimp only [edge]; split_ifs <;> norm_num
  have hcov := independent_shared_edge_covariance_bound (μ a) (μ b) (μ c) (hμ a) (hμ b) (hμ c)
    (hmass a) (hmass b) (hmass c) edge edge hedge hedge bad δ η (by dsimp only [δ]; positivity)
    (by dsimp only [η]; positivity) hbad (fun x hx => hmean b x hx) (fun x hx => hmean c x hx)
  let f : Unit ⊕ Bool → Main := fun i => match i with
    | .inl _ => a
    | .inr false => b
    | .inr true => c
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim (hab hh)
      | exact False.elim (hac hh)
      | exact False.elim (hbc hh)
      | exact False.elim (hab hh.symm)
      | exact False.elim (hac hh.symm)
      | exact False.elim (hbc hh.symm)
  let p : (Unit ⊕ Bool) ↪ Main := ⟨f,hf⟩
  have hfull : r < ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) :=
    scales.ordinary_large.trans_le (by exact_mod_cast Nat.le_add_left (scales.g*scales.ell) (scales.g*scales.m))
  have hp : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ Bool) := by
    have hh : scales.ell+3 ≤ scales.g*scales.m+scales.g*scales.ell := by
      exact_mod_cast (show (scales.ell:ℝ)+3 ≤ ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) by
        linarith only [scales.group_upper,hfull,hr16])
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_bool]
    omega
  have hp₀ : p (.inl ())=a := rfl
  have hpfalse : p (.inr false)=b := rfl
  have hptrue : p (.inr true)=c := rfl
  let A := Fin N × (Fin N × Fin N)
  let expose : canonicalReferenceConfigurations data → A := fun x => ((x a).val,(x b).val,(x c).val)
  let μprod : A → ℝ := fun xyz => μ a xyz.1*μ b xyz.2.1*μ c xyz.2.2
  have hprod (xyz : A) : 0 ≤ μprod xyz := by dsimp only [μprod]; positivity
  have hprodmass : ∑ xyz, μprod xyz=1 := by
    change (∑ xyz : Fin N × (Fin N × Fin N), μ a xyz.1*μ b xyz.2.1*μ c xyz.2.2)=1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hmass,mul_one]
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
    dsimp only [canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hdensity (xyz : A) : |(∑ x, if expose x=xyz then canonicalReferenceLaw data x else 0)-μprod xyz| ≤ ρ*μprod xyz := by
    let e : (Unit ⊕ Bool → Fin N) ≃ A := {
      toFun := fun v => (v (.inl ()),v (.inr false),v (.inr true))
      invFun := fun xyz => Sum.elim (fun _ => xyz.1) (fun bit => if bit then xyz.2.2 else xyz.2.1)
      left_inv := by
        intro v
        funext i
        rcases i with ⟨⟩|bit
        · rfl
        · cases bit <;> rfl
      right_inv := by rintro ⟨x,y,z⟩; rfl }
    have hpoint := hstar N G F scales pattern data hrank p hp
    have hh := finite_coordinate_density_equiv (fun i => μ (p i)) (canonicalReferenceLaw data)
      (fun x i => (x (p i)).val) ρ (by
        intro ω
        convert hpoint ω using 1 <;> congr!) e xyz
    have he (x : canonicalReferenceConfigurations data) : e (fun i => (x (p i)).val)=expose x := rfl
    have hw : (∏ i : Unit ⊕ Bool, μ (p i) (e.symm xyz i))=μprod xyz := by
      rw [Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_bool]
      change μ a xyz.1*(μ c xyz.2.2*μ b xyz.2.1)=μprod xyz
      dsimp only [μprod]
      ring
    simpa only [he,hw] using hh
  have hglobal := global_covariance_bound_of_exposed_marginal (canonicalReferenceLaw data) hν
    (href N G F scales pattern data hrank).2.1 expose μprod hprod hprodmass
    (fun xyz => edge xyz.1 xyz.2.1) (fun xyz => edge xyz.1 xyz.2.2)
    (fun xyz => hedge _ _) (fun xyz => hedge _ _) ρ (4*(δ+η))
    (by intro xyz; convert hdensity xyz using 1 <;> congr!) hcov
  have hbudget := source_reference_covariance_budget r δ η ρ scales.r_pos hL
    (by dsimp only [δ]; positivity) (by dsimp only [η]; positivity) (by dsimp only [ρ]; positivity) hδ hη (le_refl _)
  exact hglobal.trans hbudget.2
end BinaryAdjacencyRank
