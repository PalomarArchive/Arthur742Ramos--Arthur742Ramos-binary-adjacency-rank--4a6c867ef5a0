module
public import BinaryAdjacencyRank.CanonicalOrdinaryDegreeMean
public import BinaryAdjacencyRank.CanonicalGroupDegreeVariance
public import BinaryAdjacencyRank.FiniteDefectMoments
public import BinaryAdjacencyRank.SourceFullGroupConcentration
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- All actual ordinary-group total degree defects satisfy the source
forty-root-r bound simultaneously in one canonical physical reference law.
The group family is arbitrary subject to the literal group-size budget. -/
theorem eventually_canonical_group_defect_concentration (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ S : Fin scales.g → Finset (Fin (scales.g*scales.ell)),
      (∀ j, (S j).card ≤ scales.ell) →
      (∑ x : canonicalReferenceConfigurations data, if ∃ j : Fin scales.g, 40*r*Real.sqrt (Real.log r) ≤
        |Finset.sum (S j) (fun o : Fin (scales.g*scales.ell) => (pattern.target:ℝ)-
          ((G.comap (Sum.elim
            (fun p : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell) => (x p).val)
            (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ))|
        then canonicalReferenceLaw data x else 0) ≤ 1/(2*Real.log r) := by
  filter_upwards [eventually_canonical_ordinary_degree_mean c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_canonical_group_degree_variance c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_ge_atTop (16:ℝ)] with r hOrdMean hvariance href hr16
  intro N instN G F scales pattern data hrank hreg S hS
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let ν := canonicalReferenceLaw data
  let full := fun x : canonicalReferenceConfigurations data =>
    G.comap (Sum.elim (fun p => (x p).val) (fun a : pattern.R => data.reserve (pattern.baseline a)))
  let main := fun x : canonicalReferenceConfigurations data => G.comap (fun p => (x p).val)
  let Z := fun j x => ∑ o ∈ S j, ((pattern.target:ℝ)-(full x).degree (.inl (.inr o)))
  let m := fun j => ∑ x, ν x*Z j x
  let Smain := fun j => (S j).image (Sum.inr : Fin (scales.g*scales.ell) → Main)
  let Y := fun j x => ∑ p ∈ Smain j, ((main x).degree p:ℝ)
  let q := fun o : Fin (scales.g*scales.ell) =>
    ((pattern.H.comap (Sum.map id pattern.baseline)).degree (.inl (.inr o)):ℝ)
  let C := fun j => ∑ o ∈ S j, ((pattern.target:ℝ)-q o)
  let H : ℝ := (scales.g*scales.m+scales.g*scales.ell:ℕ)
  have hmass : ∑ x, ν x=1 := (href N G F scales pattern data hrank).2.1
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ ν x := by
    dsimp only [ν,canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hmean (j) : |m j| ≤ 4*(scales.ell:ℝ) := by
    have hh := finite_sum_defect_mean_bound ν hmass
      (fun o x => ((full x).degree (.inl (.inr o)):ℝ)) (fun _ => (pattern.target:ℝ)) (S j) 4
      (fun o _ => hOrdMean N G F scales pattern data hrank hreg o)
    have hc : ((S j).card:ℝ) ≤ scales.ell := by exact_mod_cast hS j
    exact hh.trans (by linarith only [hc])
  have hY (j) (x : canonicalReferenceConfigurations data) :
      Y j x=∑ o ∈ S j, ((main x).degree (.inr o):ℝ) := by
    dsimp only [Y,Smain]
    rw [Finset.sum_image]
    exact fun a _ b _ hh => Sum.inr_injective hh
  have hdegree (x : canonicalReferenceConfigurations data) (o) :
      ((full x).degree (.inl (.inr o)):ℝ)=((main x).degree (.inr o):ℝ)+q o := by
    have hh := (canonical_physical_reserve_degree_decomposition G pattern data x pattern.baseline).2 (.inr o)
    rw [hh,Nat.cast_add]
  have hZ (j) (x : canonicalReferenceConfigurations data) : Z j x=C j-Y j x := by
    dsimp only [Z,C]
    rw [hY,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [hdegree]
    ring
  have hH₀ : 0 ≤ H := Nat.cast_nonneg _
  have hHupper : H ≤ 3*r := by simpa only [H,Nat.add_comm] using scales.full_main_upper
  have hσ : 0 ≤ (1:ℝ)/r^6 := div_nonneg (by norm_num) (pow_nonneg scales.r_pos.le _)
  have hV (j) : (∑ x, ν x*(Z j x-m j)^2) ≤
      2*(scales.ell:ℝ)*H+((scales.ell:ℝ)*H)^2*(1/r^6) := by
    have hshift : (∑ x, ν x*(Z j x-m j)^2)=
        ∑ x, ν x*(Y j x-(∑ y, ν y*Y j y))^2 := by
      dsimp only [m]
      simp_rw [hZ]
      exact finite_variance_const_sub ν hmass (Y j) (C j)
    rw [hshift]
    have hv := hvariance N G F scales pattern data hrank hreg (Smain j)
    have hcard : ((Smain j).card:ℝ) ≤ scales.ell := by
      have hc : (Smain j).card ≤ scales.ell := by
        simpa only [Smain,Finset.card_image_of_injective _ Sum.inr_injective] using hS j
      exact_mod_cast hc
    have hprod : ((Smain j).card:ℝ)*H ≤ (scales.ell:ℝ)*H := mul_le_mul_of_nonneg_right hcard hH₀
    have hprod₀ : 0 ≤ ((Smain j).card:ℝ)*H := mul_nonneg (Nat.cast_nonneg _) hH₀
    apply hv.trans
    exact add_le_add (by linarith only [hprod])
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hprod₀ hprod 2) hσ)
  letI : NeZero scales.g := ⟨Nat.ne_of_gt scales.g_pos⟩
  have hell : (1:ℝ) ≤ scales.ell := by exact_mod_cast (Nat.succ_le_iff.mpr scales.ell_pos)
  have hellr : (scales.ell:ℝ) ≤ r := by linarith only [scales.group_upper,scales.r_pos]
  have hpositions : (scales.ell:ℝ)*(Fintype.card (Fin scales.g):ℝ) ≤ 2*r := by
    simpa only [Fintype.card_fin,Nat.cast_mul,mul_comm] using scales.ordinary_upper
  have hbound := source_full_group_concentration_budget ν hν Z m (fun _ => 4*(scales.ell:ℝ))
    r scales.ell H (Real.log r) (1/r^6) (by linarith only [hr16]) hell hellr hH₀ hHupper
    (zero_lt_one.trans_le scales.log_r_ge_one) hσ (le_refl _) hpositions hmean hV
  have hthreshold : 4*(scales.ell:ℝ)+9*r*Real.sqrt (Real.log r) ≤ 40*r*Real.sqrt (Real.log r) := by
    have hroot : 1 ≤ Real.sqrt (Real.log r) := Real.one_le_sqrt.mpr scales.log_r_ge_one
    have hh := mul_le_mul_of_nonneg_left hroot scales.r_pos.le
    nlinarith only [hh,hellr,mul_nonneg scales.r_pos.le (Real.sqrt_nonneg (Real.log r))]
  have hmono := finite_weighted_event_mass_mono ν hν
    (fun x => ∃ j : Fin scales.g, 40*r*Real.sqrt (Real.log r) ≤ |Z j x|)
    (fun x => ∃ j : Fin scales.g, 4*(scales.ell:ℝ)+9*r*Real.sqrt (Real.log r) ≤ |Z j x|) (by
      intro x hx
      obtain ⟨j,hj⟩ := hx
      exact ⟨j,hthreshold.trans hj⟩)
  have hbound' : (∑ x, if ∃ j : Fin scales.g,
      4*(scales.ell:ℝ)+9*r*Real.sqrt (Real.log r) ≤ |Z j x| then ν x else 0) ≤
      1/(2*Real.log r) := by
    convert hbound using 1 <;> congr!
  have hfinal := hmono.trans hbound'
  convert hfinal using 1 <;> congr!
end BinaryAdjacencyRank
