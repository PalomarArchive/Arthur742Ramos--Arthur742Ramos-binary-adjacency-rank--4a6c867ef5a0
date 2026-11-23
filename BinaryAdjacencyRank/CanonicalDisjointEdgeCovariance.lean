module
public import BinaryAdjacencyRank.CanonicalAmbientMarginals
public import BinaryAdjacencyRank.CoordinateDensityEquiv
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.SourceReferenceCovarianceBudget
public import BinaryAdjacencyRank.GlobalReferenceCovariance
public import BinaryAdjacencyRank.ReferenceEdgeCovariances
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Two actual edges on disjoint main roles have inverse-sixth-power
covariance under the one constructed physical reference law. -/
theorem eventually_canonical_disjoint_edge_covariance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ a b c d : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0)*
          (if G.Adj (x c).val (x d).val then 1 else 0))-
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))*
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x c).val (x d).val then 1 else 0))| ≤ 1/r^6 := by
  filter_upwards [eventually_uniform_canonical_ambient_marginals c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_source_reference_error_scales,eventually_ge_atTop (16:ℝ)] with r hcoords href herrors hr16
  intro N instN G F scales pattern data hrank a b c d hab hac had hbc hbd hcd
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let μ : Main → Fin N → ℝ := fun p y => if y ∈ canonicalMainCell data p then 1/(canonicalMainCell data p).card else 0
  have hμ (p y) : 0 ≤ μ p y := by dsimp only [μ]; split_ifs <;> positivity
  have hmass (p) : ∑ y, μ p y=1 := uniform_bank_mass _ ⟨data.main_base p,data.main_cell p⟩
  let f : Fin 4 → Main := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim (hab hh)
      | exact False.elim (hac hh)
      | exact False.elim (had hh)
      | exact False.elim (hbc hh)
      | exact False.elim (hbd hh)
      | exact False.elim (hcd hh)
      | exact False.elim (hab hh.symm)
      | exact False.elim (hac hh.symm)
      | exact False.elim (had hh.symm)
      | exact False.elim (hbc hh.symm)
      | exact False.elim (hbd hh.symm)
      | exact False.elim (hcd hh.symm)
  let p : Fin 4 ↪ Main := ⟨f,hf⟩
  have hfull : r < ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) :=
    scales.ordinary_large.trans_le (by exact_mod_cast Nat.le_add_left (scales.g*scales.ell) (scales.g*scales.m))
  have hp : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Fin 4) := by
    have hh : scales.ell+4 ≤ scales.g*scales.m+scales.g*scales.ell := by
      exact_mod_cast (show (scales.ell:ℝ)+4 ≤ ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) by
        linarith only [scales.group_upper,hfull,hr16])
    simp only [Fintype.card_fin]
    omega
  let A := (Fin N × Fin N) × (Fin N × Fin N)
  let expose : canonicalReferenceConfigurations data → A := fun x => (((x a).val,(x b).val),(x c).val,(x d).val)
  let μab : Fin N × Fin N → ℝ := fun xy => μ a xy.1*μ b xy.2
  let μcd : Fin N × Fin N → ℝ := fun xy => μ c xy.1*μ d xy.2
  have hμab (xy) : 0 ≤ μab xy := mul_nonneg (hμ a _) (hμ b _)
  have hμcd (xy) : 0 ≤ μcd xy := mul_nonneg (hμ c _) (hμ d _)
  have hmassab : ∑ xy, μab xy=1 := by
    change (∑ xy : Fin N × Fin N, μ a xy.1*μ b xy.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hmass,mul_one]
  have hmasscd : ∑ xy, μcd xy=1 := by
    change (∑ xy : Fin N × Fin N, μ c xy.1*μ d xy.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hmass,mul_one]
  let μprod : A → ℝ := fun q => μab q.1*μcd q.2
  have hprod (q : A) : 0 ≤ μprod q := mul_nonneg (hμab _) (hμcd _)
  have hprodmass : ∑ q, μprod q=1 := by
    change (∑ q : (Fin N × Fin N) × (Fin N × Fin N), μab q.1*μcd q.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hmasscd,hmassab,mul_one]
  let ρ := 4*Real.exp (-20*Real.log r)
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
    dsimp only [canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hdensity (q : A) : |(∑ x, if expose x=q then canonicalReferenceLaw data x else 0)-μprod q| ≤ ρ*μprod q := by
    let e : (Fin 4 → Fin N) ≃ A := {
      toFun := fun v => ((v 0,v 1),v 2,v 3)
      invFun := fun q => ![q.1.1,q.1.2,q.2.1,q.2.2]
      left_inv := by intro v; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨⟨w,x⟩,y,z⟩; rfl }
    have hpoint := hcoords N G F scales pattern data hrank p hp
    have hh := finite_coordinate_density_equiv (fun i => μ (p i)) (canonicalReferenceLaw data)
      (fun x i => (x (p i)).val) ρ (by intro ω; convert hpoint ω using 1 <;> congr!) e q
    have he (x : canonicalReferenceConfigurations data) : e (fun i => (x (p i)).val)=expose x := rfl
    have hw : (∏ i : Fin 4, μ (p i) (e.symm q i))=μprod q := by
      simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
      change μ a q.1.1*(μ b q.1.2*(μ c q.2.1*(μ d q.2.2*1)))=μprod q
      dsimp only [μprod,μab,μcd]
      ring
    simpa only [he,hw] using hh
  let edge : Fin N × Fin N → ℝ := fun xy => if G.Adj xy.1 xy.2 then 1 else 0
  have hedge (xy) : 0 ≤ edge xy ∧ edge xy ≤ 1 := by dsimp only [edge]; split_ifs <;> norm_num
  have hcov : |(∑ q, μprod q*edge q.1*edge q.2)-
      (∑ q, μprod q*edge q.1)*(∑ q, μprod q*edge q.2)| ≤ 0 := by
    have hh := independent_disjoint_block_covariance_zero μab μcd hmassab hmasscd edge edge
    simpa only [μprod,abs_zero] using (congrArg abs hh).le
  have hglobal := global_covariance_bound_of_exposed_marginal (canonicalReferenceLaw data) hν
    (href N G F scales pattern data hrank).2.1 expose μprod hprod hprodmass
    (fun q => edge q.1) (fun q => edge q.2) (fun q => hedge _) (fun q => hedge _) ρ 0
    (by intro q; convert hdensity q using 1 <;> congr!) hcov
  obtain ⟨hL,_,_,_⟩ := herrors _ _ scales.fourier_lower scales.z_lower_power
  have hbudget := source_reference_covariance_budget r 0 0 ρ scales.r_pos hL (le_refl _) (le_refl _)
    (by dsimp only [ρ]; positivity) (Real.exp_pos _).le (Real.exp_pos _).le (le_refl _)
  apply le_trans hglobal
  simpa only [zero_add,mul_zero] using hbudget.2
end BinaryAdjacencyRank
