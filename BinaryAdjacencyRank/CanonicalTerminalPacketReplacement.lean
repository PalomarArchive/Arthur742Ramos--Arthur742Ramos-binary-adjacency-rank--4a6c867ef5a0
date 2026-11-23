module
public import BinaryAdjacencyRank.CanonicalSupportedTerminalFamily
public import BinaryAdjacencyRank.SourceTerminalDeletionBudgets
public import BinaryAdjacencyRank.SourceTerminalAnalyticBudgets
public import BinaryAdjacencyRank.ActualTerminalPacketReplacement
public import BinaryAdjacencyRank.TranslatedPhysicalRowSum
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Actual canonical row cells satisfy terminal packet replacement with
all Fourier, atom, moment, dimension, cutoff and slicing budgets supplied
by the common source construction. Only the terminal class records remain
as structural inputs. -/
theorem exists_uniform_canonical_terminal_packet_replacement (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10000) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F₀ : ℝ)
      (scales : SourceScales (R:ℝ) (Real.log N) F₀ c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (R:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget R scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F₀),
      (binaryRank G:ℝ) ≤ Real.log N*F₀ → (reg G:ℝ) ≤ (Real.log N)^2 →
    let I := Fin (scales.ell/2) ⊕ Fin (scales.ell-scales.ell/2)
    let U := canonicalBankDirection G data.X
    let E := Module.Dual (ZMod 2) U
    let raw := canonicalBankRaw G data.X data.a data.ha
    ∀ (p : Fin scales.m → (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)))
      (row : I → (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
    let μ := fun (j : Fin scales.m) (y : Fin N) =>
      if y ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
    ∀ (K : Submodule (ZMod 2) (Fin scales.m → ZMod 2))
      (F : (Fin scales.m → Fin N) → (Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
      (g : (Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
      (T : Finset (Fin scales.m → Fin N)),
      (∀ ω w, F ω w=∑ j, w j • (traceLinearForm G U (ω j),traceConstant G data.a (ω j))) →
      (Module.finrank (ZMod 2) K:ℝ) ≤ 136*((R:ℝ)*Real.log R/Real.log N) →
      (fun _ : Fin scales.m => (1:ZMod 2)) ∈ K →
      Real.exp (-102*(R:ℝ)*Real.log R) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j) →
      (∀ w ∉ K, ∀ a, (∑ ω ∈ T.filter (fun ω => F ω w=a), ∏ j, μ j (ω j)) ≤
        Real.exp (-Real.log N/16)*(∑ ω ∈ T, ∏ j, μ j (ω j))) →
      (∀ ω ∈ T, ∀ w ∈ K, F ω w=g w) →
    ∀ (D : Submodule (ZMod 2) E),
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+Module.finrank (ZMod 2) K →
      IsProtected D data.S → (∀ w ∈ K, (g w).1 ∈ D) →
    ∀ (α : I → Module.Dual (ZMod 2) D),
    let cells := fun i => traceCell raw (data.B (.inl (row i))) D (α i)
    ∀ (W : U) (parity : Fin scales.m → ZMod 2),
      (∀ ω ∈ T, ∀ j, traceLinearForm G U (ω j) W+
        (scales.ell:ZMod 2)*traceConstant G data.a (ω j)=parity j) →
    ∀ (x₀ : ∀ i, cells i), (∑ i, raw (x₀ i).val)=W →
    let ν := fun ω => if ω ∈ T then (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0
    let Mat := fun (x : ∀ i, cells i) (ω : Fin scales.m → Fin N) i j =>
      traceLinearForm G U (ω j) (raw (x i).val)+traceConstant G data.a (ω j)
    ∃ J : Finset (Fin scales.m),
      (J.card:ℝ) ≤ A*((Module.finrank (ZMod 2) K:ℝ)+Real.log R)^2 ∧
      (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
      ((Finset.univ.filter (fun x : (∀ i, cells i) => (∑ i, raw (x i).val)=W ∧
        ∃ ω₀, 0 < ν ω₀ ∧ ∃ w : I → Fin (scales.m+1),
          (∀ i, (scales.m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*scales.m/3) ∧
          (∀ i, (∑ j, Mat x ω₀ i j)=((w i:ℕ):ZMod 2)) ∧
          ¬∃ ω, 0 < ν ω ∧ (∀ i j, j ∈ J → Mat x ω i j=Mat x ω₀ i j) ∧
            (∀ i, (Finset.univ.filter (fun j => Mat x ω i j=1)).card=(w i:ℕ)) ∧
            ∀ j : {j : Fin scales.m // j ∉ J},
              |(∑ i, if Mat x ω i j.val=1 then (1:ℝ) else 0)-
                (∑ i, (((w i:ℕ)-(J.filter (fun k => Mat x ω₀ i k=1)).card:ℕ):ℝ)/
                  Fintype.card {j : Fin scales.m // j ∉ J})| <
                    9*Real.sqrt ((scales.ell:ℝ)*Real.log R))).card:ℝ)/
        (Finset.univ.filter (fun x : (∀ i, cells i) => ∑ i, raw (x i).val=W)).card ≤
          Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F₀/32) := by
  obtain ⟨A,hA,hreplacement⟩ := exists_uniform_actual_terminal_packet_replacement
  refine ⟨A,hA,?_⟩
  have hnat : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hreplacement,
    hnat.eventually (eventually_uniform_canonical_trace_moments c₀ C₁ b κ (1/10000)
      hc₀ hc₀small hC₁ hb hbτ (by norm_num)),
    hnat.eventually (eventually_uniform_canonical_cell_atoms c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ),
    hnat.eventually (eventually_source_terminal_deletion_budgets c₀ C₁ b κ (c₀/240000)
      (by linarith only [hC₁]) hb hκ),
    hnat.eventually (eventually_source_terminal_analytic_budgets c₀ C₁ b (c₀/240000) A
      hc₀ hc₀small hC₁ hA.le)] with R hrepl htrace hatom hdel hanalytic
  intro N instN G F₀ scales pattern data hrank hregGraph
  dsimp only
  intro p row K F g T hF hK hones hT hflat hreg D hDdim hD hgD α W parity hparity x₀ hx₀
  classical
  let I := Fin (scales.ell/2) ⊕ Fin (scales.ell-scales.ell/2)
  let U := canonicalBankDirection G data.X
  let Edual := Module.Dual (ZMod 2) U
  let raw := canonicalBankRaw G data.X data.a data.ha
  let cells := fun i : I => traceCell raw (data.B (.inl (row i))) D (α i)
  let μ := fun (j : Fin scales.m) (y : Fin N) =>
    if y ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
  let ν := fun ω => if ω ∈ T then (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0
  letI : Finite Edual := Module.finite_of_finite (ZMod 2)
  letI : Fintype Edual := Fintype.ofFinite _
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype D.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D.dualCoannihilator) := Fintype.ofFinite _
  let D₀ := canonicalReserveSpan G data.X data.reserve
  letI : Fintype D₀ := Fintype.ofFinite _
  letI : Fintype D₀.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D₀.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D₀.dualCoannihilator) := Fintype.ofFinite _
  let Flin := fun ω => (LinearMap.fst (ZMod 2) Edual (ZMod 2)).comp (F ω)
  let C := fun ω w => (F ω w).2
  have hFlin (ω) (w) : Flin ω w=∑ j, w j • traceLinearForm G U (ω j) := by
    dsimp only [Flin,LinearMap.comp_apply,LinearMap.fst_apply]
    rw [hF,Prod.fst_sum]
    rfl
  have hConst (ω) (w) : C ω w=∑ j, w j*traceConstant G data.a (ω j) := by
    dsimp only [C]
    rw [hF,Prod.snd_sum]
    simp only [Prod.smul_snd,smul_eq_mul]
  have hμ (j) (y) : 0 ≤ μ j y := by
    dsimp only [μ]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rfl
  have hμmass (j) : ∑ y, μ j y=1 :=
    uniform_bank_mass _ ⟨data.main_base (p j),data.main_cell (p j)⟩
  have hstar : 0 ≤ (R:ℝ)*Real.log R/Real.log N :=
    div_nonneg (mul_nonneg scales.r_pos.le (zero_le_one.trans scales.log_r_ge_one))
      (zero_le_one.trans scales.z_ge_one)
  have hDdim' : (Module.finrank (ZMod 2) D:ℝ) ≤
      Fintype.card pattern.Q+136*((R:ℝ)*Real.log R/Real.log N) := by linarith only [hDdim,hK]
  have hD₀dim : (Module.finrank (ZMod 2) D₀:ℝ) ≤
      Fintype.card pattern.Q+136*((R:ℝ)*Real.log R/Real.log N) := by
    rw [show Module.finrank (ZMod 2) D₀=Fintype.card pattern.Q from finrank_span_eq_card data.reserve_independent]
    linarith only [hstar]
  have hatoms (j) (a : Edual) :
      (∑ y : Fin N, if traceLinearForm G U y=a then μ j y else 0) ≤ Real.exp (-(1/2:ℝ)*Real.log N) := by
    convert hatom N G F₀ scales pattern data hrank hregGraph D₀ hD₀dim data.reserve_protected
      (.inl (p j)) (data.α (p j)) a using 1 <;> congr!
  obtain ⟨k,E,hE,hklo,hkhi,hdyad,hrow,hall⟩ := htrace N G F₀ scales pattern data hrank
  have hErow : (E+Real.log R)/(c₀/F₀) ≤ (1/10000:ℝ)*(scales.ell:ℝ) := by
    linarith only [hrow,Real.sqrt_nonneg (R:ℝ)]
  have hcell (i : I) := hall D hDdim' hD (.inl (row i)) (α i)
  dsimp only at hcell
  choose base hbase hsize hspan hambient u htranslate hgap hmoment using hcell
  let v : D.dualCoannihilator := ∑ i : I, u i (x₀ i).val
  have hv : (v:U)=W-∑ i : I, raw (base i) := by
    dsimp only [v]
    rw [Submodule.coe_sum]
    simp_rw [htranslate _ _ (x₀ _).property]
    rw [Finset.sum_sub_distrib,hx₀]
  have hcompat (x : ∀ i, cells i) : (∑ i, raw (x i).val)=W ↔ (∑ i, u i (x i).val)=v :=
    translated_physical_row_sum_iff D.dualCoannihilator.subtype D.dualCoannihilator.subtype_injective
      (fun _ x => raw x.val) (fun i => raw (base i)) (fun i x => u i x.val)
      (fun i x => htranslate i x.val x.property) W v hv x
  have hmasspos : 0 < ∑ ω ∈ T, ∏ j, μ j (ω j) := (Real.exp_pos _).trans_le hT
  have hTnonempty : T.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hmasspos
    exact (lt_irrefl 0) hmasspos
  obtain ⟨ωbase,hωbase⟩ := hTnonempty
  obtain ⟨e,he⟩ := exists_coefficient_dot_duality (J := Fin scales.m)
  have hscalar := hdel (Real.log N) F₀ scales (Fintype.card pattern.Q) (Module.finrank (ZMod 2) K)
    (Nat.cast_nonneg _) pattern.reserve_card_bound (Nat.cast_nonneg _) hK
  dsimp only at hscalar
  obtain ⟨hKpower,hsmall,hlarge,ht,hdecay,hcz,hcost,hcut⟩ := hscalar
  have han := hanalytic (Real.log N) F₀ scales (Module.finrank (ZMod 2) K) E (Real.log N*F₀)
    (Nat.cast_nonneg _) hK hE hErow (le_refl _)
  dsimp only at han
  obtain ⟨hEθ,hθ,hell,hmθ,hdθ,hlogell,hθz,hmix,hentropy⟩ := han
  have hcardI : Fintype.card I=scales.ell := by
    simp only [I,Fintype.card_sum,Fintype.card_fin]
    omega
  have hellr : (scales.ell:ℝ) ≤ (R:ℝ) := by linarith only [scales.group_upper,scales.r_pos]
  have hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator:ℝ) ≤ Real.log N*F₀ := by
    have h₁ : Module.finrank (ZMod 2) D.dualCoannihilator ≤ Module.finrank (ZMod 2) U := Submodule.finrank_le D.dualCoannihilator
    have h₂ : (Module.finrank (ZMod 2) D.dualCoannihilator:ℝ) ≤ binaryRank G := by
      exact_mod_cast h₁.trans data.dimension_bound
    exact h₂.trans hrank
  have hScard := protected_double_sumset_exponential_card_bound D data.S
    ((Fintype.card pattern.Q:ℝ)+Module.finrank (ZMod 2) K) κ (Real.log N) hDdim data.spectrum_size
  have hflat' (w) (hw : w ∉ K) (a : Edual) (d : ZMod 2) :
      (∑ ω ∈ T, if (Flin ω w,C ω w)=(a,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-(1/16:ℝ)*Real.log N)*(∑ ω ∈ T, ∏ j, μ j (ω j)) := by
    have hh := hflat w hw (a,d)
    rw [Finset.sum_filter] at hh
    have he : -(1/16:ℝ)*Real.log N= -Real.log N/16 := by ring
    rw [he]
    convert hh using 1 <;> congr!
  have hreg' (ω) (hω : ω ∈ T) (w) (hw : w ∈ K) : (Flin ω w,C ω w)=g w := by
    change ((F ω w).1,(F ω w).2)=g w
    rw [Prod.mk.eta,hreg ω hω w hw]
  have hparity' (ω) (hω : ω ∈ T) (j) :
      traceLinearForm G U (ω j) ((v:U)+∑ i : I, raw (base i))+
        (Fintype.card I:ZMod 2)*traceConstant G data.a (ω j)=parity j := by
    rw [hv,sub_add_cancel,hcardI]
    exact hparity ω hω j
  let q₀ := ⌈4*(102*(R:ℝ)*Real.log R)/((1/4:ℝ)*Real.log N)⌉₊+1
  have hresult := hrepl scales.m scales.ell q₀ K e he scales.packet_lower scales.packet_upper
    scales.group_lower hellr hKpower hones D cells
    (fun i => ⟨base i,hbase i⟩) raw (fun i => raw (base i)) u htranslate v
    μ hμ hμmass (fun _ y => traceLinearForm G U y)
    (1/2) (1/16) (1/4) (1/64) (Real.log N) (102*(R:ℝ)*Real.log R)
    (((Fintype.card pattern.Q:ℝ)+Module.finrank (ZMod 2) K)*Real.log 2+2*κ*Real.log N)
    (sourceFourierScale c₀ C₁ (Real.log N) F₀) (by intro j a; convert hatoms j a using 1 <;> congr!)
    Flin hFlin C data.S T (by
      convert hT using 1 <;> congr 1 <;> ring) hflat' hScard hsmall hlarge
    (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2)] using ht) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2)] using hdecay)
    hcz (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2),q₀] using hcost) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2),q₀] using hcut)
    ν (by intro ω; dsimp only [ν]; congr!) (fun _ y => traceConstant G data.a y) g hConst hreg' hgD
    parity hparity' x₀ rfl ωbase hωbase E (c₀/F₀) (2*2^k) hdyad hmoment hgap (by
      intro i L hL
      convert hambient i L hL using 1 <;> congr 1 <;> ring)
    hmix hEθ (Real.log N*F₀) hθ (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2)] using hell)
    hdimU hmθ (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2),div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hdθ)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2)] using hlogell) (by convert hθz using 1 <;> ring)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le (Nat.div_le_self scales.ell 2),Nat.cast_add,Nat.cast_one] using hentropy)
  obtain ⟨J,hJ,hJsmall,hprob⟩ := hresult
  refine ⟨J,hJ,hJsmall,?_⟩
  apply le_of_eq_of_le ?_ hprob
  congr 1
  · apply congrArg (fun n : ℕ => (n:ℝ))
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    convert and_congr (hcompat x) Iff.rfl using 1 <;> congr!
  · apply congrArg (fun n : ℕ => (n:ℝ))
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hcompat x
end BinaryAdjacencyRank
