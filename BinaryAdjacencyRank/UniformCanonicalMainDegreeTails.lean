module
public import BinaryAdjacencyRank.UniformCanonicalDegreeTails
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.SourceSplitDegreeTailBudget
public import BinaryAdjacencyRank.FiniteGraphStarSplit
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Splitting the actual full main neighborhood into two permitted
exposures gives the calibrated source degree bound for every main role. -/
theorem eventually_uniform_canonical_main_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (a : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) (q d : ℝ),
      |((((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ)-1)/2+q-d)| ≤ 3 →
      (∑ x : canonicalReferenceConfigurations data, if 20*Real.sqrt (r*Real.log r) ≤
        |((G.comap (fun p => (x p).val)).degree a:ℝ)+q-d| then canonicalReferenceLaw data x else 0) ≤
        12*Real.exp (-10*Real.log r) := by
  filter_upwards [eventually_uniform_canonical_degree_tails c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_source_reference_error_scales,eventually_ge_atTop (16:ℝ)] with r htails herrors hr16
  intro N instN G F scales pattern data hrank hreg a q d hcal
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let n : ℕ := Fintype.card Main
  let n₁ := (n-1)/2
  let n₂ := n-1-n₁
  have hn : n=scales.g*scales.m+scales.g*scales.ell := by simp only [n,Main,Fintype.card_sum,Fintype.card_fin]
  have hnupper : (n:ℝ) ≤ 3*r := by rw [hn]; simpa only [Nat.add_comm] using scales.full_main_upper
  have hnlower : r < (n:ℝ) := scales.ordinary_large.trans_le (by rw [hn]; exact_mod_cast Nat.le_add_left (scales.g*scales.ell) (scales.g*scales.m))
  have hn8 : 8 ≤ n := by exact_mod_cast (show (8:ℝ) ≤ n by linarith only [hr16,hnlower])
  have hn₁ : 0 < n₁ := by dsimp only [n₁]; omega
  have hn₂ : 0 < n₂ := by dsimp only [n₂,n₁]; omega
  have hparts : n₁+n₂+1=n := by dsimp only [n₁,n₂]; omega
  have hhalf₁ : 2*n₁ ≤ n := by dsimp only [n₁]; omega
  have hhalf₂ : 2*n₂ ≤ n := by dsimp only [n₁,n₂]; omega
  have hN₁r : (n₁:ℝ) ≤ 3*r/2 := by
    have hh : 2*(n₁:ℝ) ≤ n := by exact_mod_cast hhalf₁
    linarith only [hh,hnupper]
  have hN₂r : (n₂:ℝ) ≤ 3*r/2 := by
    have hh : 2*(n₂:ℝ) ≤ n := by exact_mod_cast hhalf₂
    linarith only [hh,hnupper]
  have hellfour : 4*scales.ell ≤ n := by
    have hh := scales.group_upper
    have hr := scales.r_pos
    exact_mod_cast (show 4*(scales.ell:ℝ) ≤ (n:ℝ) by linarith only [hh,hnlower,hr])
  let p₀ : Unit ↪ Main := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨e,he⟩ := exists_injective_exposure_moment_split p₀ n₁ (by simp only [Fintype.card_unit]; dsimp only [n₁,n]; omega)
  have he₀ : e (.inl ())=a := he ()
  let p₁ : (Unit ⊕ Fin n₁) ↪ Main :=
    ⟨fun v => e (Sum.map id Sum.inl v),e.injective.comp (Sum.map_injective.mpr ⟨Function.injective_id,Sum.inl_injective⟩)⟩
  let p₂ : (Unit ⊕ Fin n₂) ↪ Main :=
    ⟨fun v => e (Sum.map id Sum.inr v),e.injective.comp (Sum.map_injective.mpr ⟨Function.injective_id,Sum.inr_injective⟩)⟩
  have hp₁₀ : p₁ (.inl ())=a := he₀
  have hp₂₀ : p₂ (.inl ())=a := he₀
  have hp₁i (i : Fin n₁) : p₁ (.inr i)=e (.inr (.inl i)) := rfl
  have hp₂i (i : Fin n₂) : p₂ (.inr i)=e (.inr (.inr i)) := rfl
  have hp₁ : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ Fin n₁) := by
    rw [← hn,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega
  have hp₂ : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ Fin n₂) := by
    rw [← hn,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega
  let δ := Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2
  let η := Real.exp (-Real.log N/4)
  let ρ := 4*Real.exp (-20*Real.log r)
  let Z₁ := fun x : canonicalReferenceConfigurations data =>
    ∑ i : Fin n₁, if G.Adj (x a).val (x (e (.inr (.inl i)))).val then (1:ℝ) else 0
  let Z₂ := fun x : canonicalReferenceConfigurations data =>
    ∑ i : Fin n₂, if G.Adj (x a).val (x (e (.inr (.inr i)))).val then (1:ℝ) else 0
  obtain ⟨hL,hδ,hη,hρ⟩ := herrors _ _ scales.fourier_lower scales.z_lower_power
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
    dsimp only [canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hνscale (v : ℝ) (hv : 0 ≤ v) : (1+ρ)*v ≤ 2*v := mul_le_mul_of_nonneg_right (by linarith only [hρ]) hv
  let ε := 8*Real.sqrt (r*Real.log r)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  let α₁ := 2*(η+2*Real.exp (-ε^2/(4*(n₁:ℝ))))
  let α₂ := 2*(η+2*Real.exp (-ε^2/(4*(n₂:ℝ))))
  letI : NeZero n₁ := ⟨by omega⟩
  letI : NeZero n₂ := ⟨by omega⟩
  have ht₁ : (∑ x, if ε+(n₁:ℝ)*δ ≤ |Z₁ x-(n₁:ℝ)/2| then canonicalReferenceLaw data x else 0) ≤ α₁ := by
    have hh := htails N G F scales pattern data hrank hreg p₁ hp₁ ε hε
    simp only [Fintype.card_fin] at hh
    change (∑ x : canonicalReferenceConfigurations data,
      if ε+(n₁:ℝ)*δ ≤ |(∑ i : Fin n₁,
        if G.Adj (x (e (.inl ()))).val (x (e (.inr (.inl i)))).val then (1:ℝ) else 0)-(n₁:ℝ)/2|
      then canonicalReferenceLaw data x else 0) ≤
        (1+ρ)*(η+2*Real.exp (-ε^2/(4*(n₁:ℝ)))) at hh
    rw [he₀] at hh
    exact hh.trans (hνscale _ (by dsimp only [η]; positivity))
  have ht₂ : (∑ x, if ε+(n₂:ℝ)*δ ≤ |Z₂ x-(n₂:ℝ)/2| then canonicalReferenceLaw data x else 0) ≤ α₂ := by
    have hh := htails N G F scales pattern data hrank hreg p₂ hp₂ ε hε
    simp only [Fintype.card_fin] at hh
    change (∑ x : canonicalReferenceConfigurations data,
      if ε+(n₂:ℝ)*δ ≤ |(∑ i : Fin n₂,
        if G.Adj (x (e (.inl ()))).val (x (e (.inr (.inr i)))).val then (1:ℝ) else 0)-(n₂:ℝ)/2|
      then canonicalReferenceLaw data x else 0) ≤
        (1+ρ)*(η+2*Real.exp (-ε^2/(4*(n₂:ℝ)))) at hh
    rw [he₀] at hh
    exact hh.trans (hνscale _ (by dsimp only [η]; positivity))
  have hsplit := finite_split_degree_tail (canonicalReferenceLaw data) hν Z₁ Z₂
    ((n₁:ℝ)/2) ((n₂:ℝ)/2) (ε+(n₁:ℝ)*δ) (ε+(n₂:ℝ)*δ) α₁ α₂ ht₁ ht₂
  have hbudget := source_split_degree_tail_budget r δ η n₁ n₂ scales.r_pos scales.log_r_ge_one
    hn₁ hn₂ hN₁r hN₂r (by dsimp only [δ]; positivity) hδ hη
  have hcenter : (n₁:ℝ)/2+(n₂:ℝ)/2=((n:ℝ)-1)/2 := by
    have hh : (n₁:ℝ)+n₂+1=n := by exact_mod_cast hparts
    linarith only [hh]
  have hdegree (x : canonicalReferenceConfigurations data) :
      ((G.comap (fun p => (x p).val)).degree a:ℝ)=Z₁ x+Z₂ x := by
    exact finite_graph_degree_two_star_blocks (G.comap (fun p => (x p).val)) e a he₀
  have hthreshold : (ε+(n₁:ℝ)*δ)+(ε+(n₂:ℝ)*δ)+3 ≤ 20*Real.sqrt (r*Real.log r) := by
    have hh := hbudget.1
    rw [Nat.cast_add] at hh
    dsimp only [ε]
    linarith only [hh]
  have hmono := finite_weighted_event_mass_mono (canonicalReferenceLaw data) hν
    (fun x => 20*Real.sqrt (r*Real.log r) ≤ |((G.comap (fun p => (x p).val)).degree a:ℝ)+q-d|)
    (fun x => (ε+(n₁:ℝ)*δ)+(ε+(n₂:ℝ)*δ) ≤ |Z₁ x+Z₂ x-((n₁:ℝ)/2+(n₂:ℝ)/2)|) (by
      intro x hx
      have hc : |((G.comap (fun p => (x p).val)).degree a:ℝ)+q-d| ≤
          |Z₁ x+Z₂ x-((n:ℝ)-1)/2|+3 := by
        rw [hdegree]
        have hh := abs_add_le (Z₁ x+Z₂ x-((n:ℝ)-1)/2) (((n:ℝ)-1)/2+q-d)
        have hcal' : |((n:ℝ)-1)/2+q-d| ≤ 3 := by simpa only [hn] using hcal
        convert hh.trans (add_le_add (le_refl _) hcal') using 1 <;> congr 1 <;> ring
      rw [hcenter]
      linarith only [hx,hc,hthreshold])
  exact hmono.trans (hsplit.trans hbudget.2)
end BinaryAdjacencyRank
