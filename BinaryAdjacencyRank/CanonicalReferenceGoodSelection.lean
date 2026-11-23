module
public import BinaryAdjacencyRank.CanonicalFiniteSetDegreeTails
public import BinaryAdjacencyRank.UniformCanonicalOrdinaryDegreeTails
public import BinaryAdjacencyRank.CanonicalGroupDefectConcentration
public import BinaryAdjacencyRank.SourceReferenceFailureBudget
public import BinaryAdjacencyRank.SimultaneousColumnConcentration
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- All reference degree controls, group defects and supplied packet
replacement events hold in one positive-mass physical configuration. -/
theorem eventually_canonical_reference_good_selection (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
    let Cfg := canonicalReferenceConfigurations data
    let full := fun x : Cfg => G.comap (Sum.elim (fun p => (x p).val)
      (fun a : pattern.R => data.reserve (pattern.baseline a)))
    let deviation := fun (p : Main) (S : Finset Main) (x : Cfg) =>
      |(∑ q ∈ S, if G.Adj (x p).val (x q).val then (1:ℝ) else 0)-(S.card:ℝ)/2|
    ∀ (packet : Fin (scales.g*scales.ell) → Finset Main)
      (own exterior : Fin (scales.g*scales.m) → Finset Main),
      (∀ o, (.inr o:Main) ∉ packet o ∧
        scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(packet o).card) ∧
        (packet o).card=scales.m) →
      (∀ c, (.inl c:Main) ∉ own c ∧
        scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(own c).card) ∧
        (own c).card=scales.ell) →
      (∀ c, (.inl c:Main) ∉ exterior c ∧
        scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(exterior c).card) ∧
        ((exterior c).card:ℝ) ≤ 3*r) →
    ∀ (groups : Fin scales.g → Finset (Fin (scales.g*scales.ell))),
      (∀ j, (groups j).card ≤ scales.ell) →
    ∀ (P : Fin scales.g → Cfg → Prop),
      (∀ j, (∑ x : Cfg, if ¬P j x then canonicalReferenceLaw data x else 0) ≤
        2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log r))+
          Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32)) →
    ∃ x : Cfg, 0 < canonicalReferenceLaw data x ∧ (∀ j, P j x) ∧
      (∀ o, |((full x).degree (.inl (.inr o)):ℝ)-pattern.target| ≤ 20*Real.sqrt (r*Real.log r)) ∧
      (∀ o, deviation (.inr o) (packet o) x ≤ 9*Real.sqrt ((scales.m:ℝ)*Real.log r)) ∧
      (∀ c, deviation (.inl c) (own c) x ≤ 9*Real.sqrt ((scales.ell:ℝ)*Real.log r)) ∧
      (∀ c, deviation (.inl c) (exterior c) x ≤ 17*Real.sqrt (r*Real.log r)) ∧
      ∀ j, |∑ o ∈ groups j, ((pattern.target:ℝ)-(full x).degree (.inl (.inr o)))| ≤
        40*r*Real.sqrt (Real.log r) := by
  filter_upwards [eventually_canonical_finite_set_degree_tails c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_uniform_canonical_ordinary_degree_tails c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_canonical_group_defect_concentration c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ,
    eventually_source_reference_failure_budget,eventually_ge_atTop (2:ℝ)]
    with r htail hord hgroup href hbudget hr
  intro N instN G F scales pattern data hrank hreg Main Cfg full deviation
    packet own exterior hpacket hown hext groups hgroups P hP
  classical
  let ν := canonicalReferenceLaw data
  let err := Real.exp (-10*Real.log r)
  let δ := 2*(Real.exp (-Real.log N/4)+2*err)+
    Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32)
  let K := Fin scales.g ⊕ (Fin (scales.g*scales.ell) ⊕
    (Fin (scales.g*scales.ell) ⊕ (Fin (scales.g*scales.m) ⊕ (Fin (scales.g*scales.m) ⊕ Unit))))
  let Bad : K → Cfg → Prop := Sum.elim (fun j x => ¬P j x)
    (Sum.elim (fun o x => 20*Real.sqrt (r*Real.log r) <
      |((full x).degree (.inl (.inr o)):ℝ)-pattern.target|)
      (Sum.elim (fun o x => 9*Real.sqrt ((scales.m:ℝ)*Real.log r) < deviation (.inr o) (packet o) x)
        (Sum.elim (fun c x => 9*Real.sqrt ((scales.ell:ℝ)*Real.log r) < deviation (.inl c) (own c) x)
          (Sum.elim (fun c x => 17*Real.sqrt (r*Real.log r) < deviation (.inl c) (exterior c) x)
            (fun _ x => ∃ j, 40*r*Real.sqrt (Real.log r) ≤
              |∑ o ∈ groups j, ((pattern.target:ℝ)-(full x).degree (.inl (.inr o)))|)))))
  let cost : K → ℝ := Sum.elim (fun _ => δ)
    (Sum.elim (fun _ => 12*err) (Sum.elim (fun _ => 6*err)
      (Sum.elim (fun _ => 6*err) (Sum.elim (fun _ => 6*err) (fun _ => 1/(2*Real.log r))))))
  have hν (x : Cfg) : 0 ≤ ν x := by
    dsimp only [ν,canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hm : (scales.m:ℝ) ≤ 3*r := by
    have hh : (scales.m:ℝ) ≤ ((scales.g*scales.m:ℕ):ℝ) := by exact_mod_cast scales.m_le_t
    have hfull := scales.full_main_upper
    rw [Nat.cast_add] at hfull
    nlinarith only [hh,hfull,(Nat.cast_nonneg (scales.g*scales.ell) : (0:ℝ) ≤ (scales.g*scales.ell:ℕ))]
  have hell : (scales.ell:ℝ) ≤ 3*r := by linarith only [scales.group_upper,scales.r_pos]
  have hbound (k : K) : (∑ x : Cfg, if Bad k x then ν x else 0) ≤ cost k := by
    rcases k with j | o | o | c | c | u <;>
      dsimp only [Bad,cost,Sum.elim_inl,Sum.elim_inr,ν,δ,err,deviation]
    · convert hP j using 1 <;> congr!
    · apply le_trans ?_ (hord N G F scales pattern data hrank hreg o)
      apply Finset.sum_le_sum
      intro x _
      split_ifs <;> first | rfl | exact hν x | linarith
    · have hh := (htail N G F scales pattern data hrank hreg (.inr o) (packet o)
        (hpacket o).1 (hpacket o).2.1 (by simpa only [(hpacket o).2.2] using hm)).2
      simp only [(hpacket o).2.2] at hh
      simp only [(hpacket o).2.2]
      convert hh using 1 <;> congr!
    · have hh := (htail N G F scales pattern data hrank hreg (.inl c) (own c)
        (hown c).1 (hown c).2.1 (by simpa only [(hown c).2.2] using hell)).2
      simp only [(hown c).2.2] at hh ⊢
      convert hh using 1 <;> congr!
    · have hh := (htail N G F scales pattern data hrank hreg (.inl c) (exterior c)
        (hext c).1 (hext c).2.1 (hext c).2.2).1
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 6)
      exact Real.exp_le_exp.mpr (by linarith only [scales.log_r_ge_one])
    · convert hgroup N G F scales pattern data hrank hreg groups hgroups using 1 <;> congr!
  have hcost : (∑ k : K, cost k) < 1 := by
    have hb₀ := hbudget scales.g (sourceFourierScale c₀ C₁ (Real.log N) F) (Real.log N)
      (Nat.cast_nonneg _) scales.groups_le_r scales.fourier_lower
      (by
        exact (Real.exp_le_exp.mpr (show (94/100:ℝ)*Real.log r ≤ (99/100:ℝ)*Real.log r by
          linarith only [scales.log_r_ge_one])).trans scales.z_lower_power)
    have htotal := scales.full_main_upper
    rw [Nat.cast_add] at htotal
    have herror : 0 < err := Real.exp_pos _
    have hpoly : 18*((scales.g*scales.ell:ℕ):ℝ)+12*((scales.g*scales.m:ℕ):ℝ) ≤ 32*r^2 := by
      have hn : (0:ℝ) ≤ (scales.g*scales.m:ℕ) := Nat.cast_nonneg _
      nlinarith only [htotal,hn,hr]
    have hh := mul_le_mul_of_nonneg_right hpoly herror.le
    dsimp only [K,cost]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul]
    change (scales.g:ℝ)*δ+_ < 1
    dsimp only [δ,err] at *
    nlinarith only [hb₀,hh]
  have hbad := (finite_weighted_event_union_bound ν hν Bad).trans
    (Finset.sum_le_sum (fun k _ => hbound k))
  obtain ⟨x,hpos,hgood⟩ := exists_positive_mass_outside_event ν
    (href N G F scales pattern data hrank).2.1 (fun x => ∃ k, Bad k x) (hbad.trans_lt hcost)
  refine ⟨x,hpos,?_,?_,?_,?_,?_,?_⟩
  · intro j
    by_contra hj
    exact hgood ⟨.inl j,hj⟩
  · intro o
    exact le_of_not_gt (fun h => hgood ⟨.inr (.inl o),h⟩)
  · intro o
    exact le_of_not_gt (fun h => hgood ⟨.inr (.inr (.inl o)),h⟩)
  · intro c
    exact le_of_not_gt (fun h => hgood ⟨.inr (.inr (.inr (.inl c))),h⟩)
  · intro c
    exact le_of_not_gt (fun h => hgood ⟨.inr (.inr (.inr (.inr (.inl c)))),h⟩)
  · intro j
    exact le_of_lt (lt_of_not_ge (fun h => hgood ⟨.inr (.inr (.inr (.inr (.inr ())))),j,h⟩))
end BinaryAdjacencyRank
