module
public import BinaryAdjacencyRank.UniformCanonicalCellAtoms
public import BinaryAdjacencyRank.SourcePacketGenericBudgets
public import BinaryAdjacencyRank.ReferenceSupportedGenericTerminalFamily
public import BinaryAdjacencyRank.RegisteredExtension
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Actual canonical physical packet cells construct the supported,
four-record terminal family with the source constants. All atom, entropy,
rank and trace hypotheses are discharged from the same graph data. -/
theorem eventually_canonical_supported_terminal_family (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/100) :
    ∀ᶠ r₀ : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F₀ : ℝ)
      (scales : SourceScales (r₀:ℝ) (Real.log N) F₀ c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (r₀:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r₀ scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F₀),
      (binaryRank G:ℝ) ≤ Real.log N*F₀ → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (p : Fin scales.m → (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)))
      (H : ℕ), H ≤ scales.g*scales.ell → ∀ (outside : Fin H → Fin N)
      (parity : (Fin scales.m → Fin N) → Fin scales.m → ZMod 2),
    let U := canonicalBankDirection G data.X
    let E := Module.Dual (ZMod 2) U
    ∀ [Fintype E],
    let D₀ := canonicalReserveSpan G data.X data.reserve
    let μ := fun (j : Fin scales.m) (x : Fin N) =>
      if x ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
    let f := fun (_ : Fin scales.m) (x : Fin N) => (traceLinearForm G U x,traceConstant G data.a x)
    let label := vertexLabel G
    let adj := fun (i : Fin H) (x : Fin N) => G.Adj (outside i) x
    let ν := fun ω : Fin scales.m → Fin N => ∏ j, μ j (ω j)
    ∃ F : (Fin scales.m → Fin N) → (Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2),
      (∀ ω c, F ω c=∑ j, c j • f j (ω j)) ∧
    letI : DecidableEq (E × ZMod 2) := Classical.decEq _
    let A := Finset.univ.filter (fun ω : Fin scales.m → (Fin N) =>
      (0 < ∏ j, μ j (ω j)) ∧ (∀ c : Fin scales.m → ZMod 2, c ≠ 0 →
      (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+data.S+data.S))
    let Rec := (Fin H → Fin (scales.m+1)) × (Fin scales.m → Fin (H+1)) × (LabelSpace G) × (Fin scales.m → ZMod 2)
    let C₀ := 2*((2:ℝ)+5)
    ∃ rec : (Fin scales.m → (Fin N)) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin scales.m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin scales.m => adj i (y' j))).card) ∧
        (∀ j : Fin scales.m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin scales.m → (Fin N)))
      (L : Rec → List ((Submodule (ZMod 2) (Fin scales.m → ZMod 2) ×
        ((Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))) × Finset (Fin scales.m → (Fin N)))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ (1:ℝ)*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log (r₀:ℝ))) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*(r₀:ℝ)*Real.log (r₀:ℝ)/((1/2:ℝ)*Real.log N) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-(1/2:ℝ)*Real.log N/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*(r₀:ℝ)*Real.log (r₀:ℝ)) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  have hnat : Tendsto (fun r₀ : ℕ => (r₀:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_uniform_canonical_cell_atoms c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ),
    hnat.eventually (eventually_source_packet_generic_budgets κ hκ),
    eventually_ge_atTop (2:ℕ)] with r₀ hatom hbudget hR
  intro N instN G F₀ scales pattern data hrank hreg p H hH outside parity
  classical
  dsimp only
  intro instE
  let U := canonicalBankDirection G data.X
  let E := Module.Dual (ZMod 2) U
  let D₀ := canonicalReserveSpan G data.X data.reserve
  letI : Fintype D₀ := Fintype.ofFinite _
  letI : Fintype D₀.dualCoannihilator := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) D₀.dualCoannihilator) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) D₀.dualCoannihilator) := Fintype.ofFinite _
  let μ := fun (j : Fin scales.m) (x : Fin N) =>
    if x ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
  let f := fun (_ : Fin scales.m) (x : Fin N) => (traceLinearForm G U x,traceConstant G data.a x)
  have hcomb : ∃ F : (Fin scales.m → Fin N) →
      (Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2),
      ∀ ω c, F ω c=∑ j, c j • f j (ω j) :=
    exists_packet_combination_maps (E := E × ZMod 2) scales.m f
  rcases hcomb with ⟨F,hF⟩
  refine ⟨F,hF,?_⟩
  have hμ (j) (x) : 0 ≤ μ j x := by
    dsimp only [μ]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rfl
  have hmass (j) : ∑ x, μ j x=1 :=
    uniform_bank_mass _ ⟨data.main_base (p j),data.main_cell (p j)⟩
  have hDcard : Module.finrank (ZMod 2) D₀=Fintype.card pattern.Q :=
    finrank_span_eq_card data.reserve_independent
  have hstar : 0 ≤ (r₀:ℝ)*Real.log r₀/Real.log N :=
    div_nonneg (mul_nonneg scales.r_pos.le (zero_le_one.trans scales.log_r_ge_one))
      (zero_le_one.trans scales.z_ge_one)
  have hDdim : (Module.finrank (ZMod 2) D₀:ℝ) ≤
      Fintype.card pattern.Q+136*((r₀:ℝ)*Real.log r₀/Real.log N) := by
    rw [hDcard]; linarith only [hstar]
  have hab (j) (a : E) : (∑ x : Fin N, if (f j x).1=a then μ j x else 0) ≤
      Real.exp (-(1/2:ℝ)*Real.log N) := by
    convert hatom N G F₀ scales pattern data hrank hreg D₀ hDdim data.reserve_protected
      (.inl (p j)) (data.α (p j)) a using 1 <;> congr!
  have hgen := hbudget scales.m (Fintype.card pattern.Q) (Real.log N)
    scales.packet_upper pattern.reserve_card_bound scales.z_lower_power
  have hmreal : (scales.m:ℝ) ≤ (r₀:ℝ) := by
    calc
      _ ≤ ((scales.g*scales.m:ℕ):ℝ) := by exact_mod_cast scales.m_le_t
      _ ≤ Real.exp ((55/100:ℝ)*Real.log r₀) := scales.controller_upper
      _ ≤ Real.exp (Real.log r₀) := Real.exp_le_exp.mpr (by nlinarith only [scales.log_r_ge_one])
      _ = (r₀:ℝ) := Real.exp_log scales.r_pos
  have hm : scales.m ≤ r₀ := by exact_mod_cast hmreal
  have hH' : H ≤ 2*r₀ := by
    have hh : (H:ℝ) ≤ 2*(r₀:ℝ) := (show (H:ℝ) ≤ (scales.g*scales.ell:ℕ) by exact_mod_cast hH).trans scales.ordinary_upper
    exact_mod_cast hh
  have hFlog : F₀ ≤ Real.log (r₀:ℝ) := by
    have hh : F₀ ≤ F₀^3 := le_self_pow₀ scales.F_ge_one (by decide : 3≠0)
    exact hh.trans scales.F_log_r
  have hdim : (Module.finrank (ZMod 2) (LabelSpace G):ℝ) ≤ 2*(r₀:ℝ)*Real.log r₀ := by
    rw [labelSpace_finrank]
    exact hrank.trans (mul_le_mul scales.z_upper hFlog
      (zero_le_one.trans scales.F_ge_one) (by positivity : (0:ℝ) ≤ 2*(r₀:ℝ)))
  have hh := exists_reference_supported_generic_terminal_packet_family scales.m H r₀ μ hμ hmass f F hF
    D₀ data.S 2 (Real.log N) (Fintype.card pattern.Q) κ (by norm_num) hR
    (zero_lt_one.trans_le scales.z_ge_one) (by rw [hDcard]) data.spectrum_size hgen.1 hH' hm hdim hgen.2 (by intro j a; convert hab j a using 1 <;> congr!)
    (fun i x => G.Adj (outside i) x) (vertexLabel G) parity
    (fun ω => ∏ j, μ j (ω j)) 1 (by norm_num) (by intro ω; rw [one_mul])
  dsimp only [U,E,D₀,μ,f] at hh
  obtain ⟨rec,hrec,Rest,L,hdiscard,hdata⟩ := hh
  refine ⟨rec,?_,Rest,L,?_,?_⟩
  · intro y y' heq
    obtain ⟨h1,h2,h3,h4⟩ := hrec y y' heq
    refine ⟨?_,?_,?_,h4⟩
    · intro i
      convert h1 i using 1 <;> congr!
    · intro j
      convert h2 j using 1 <;> congr!
    · exact h3
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,μ,one_mul,Finset.mem_add,Set.mem_toFinset] at hdiscard ⊢
    convert hdiscard using 1 <;> congr!
  · intro c
    obtain ⟨hRest,hLeaf,hPair,hDisjoint,hCover⟩ := hdata c
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro ω hω
      have hx := hRest hω
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_add,Set.mem_toFinset] at hx ⊢
      convert hx using 1 <;> congr!
    · intro t ht
      obtain ⟨hsub,hreg,hdepth,hflat,hmass⟩ := hLeaf t ht
      refine ⟨?_,hreg,?_,?_,?_⟩
      · intro ω hω
        have hx := hsub hω
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_add,Set.mem_toFinset] at hx ⊢
        convert hx using 1 <;> congr!
      · convert hdepth using 1 <;> congr!
      · intro w hw a
        convert hflat w hw a using 1 <;> congr!
      · convert hmass using 1 <;> congr!
    · exact hPair
    · exact hDisjoint
    · intro ω hω
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_add,Set.mem_toFinset] at hω hCover
      apply hCover ω
      convert hω using 1 <;> congr!
end BinaryAdjacencyRank
