module
public import BinaryAdjacencyRank.CanonicalReserveData
public import BinaryAdjacencyRank.SourceScales
public import BinaryAdjacencyRank.SourceConditioningDimension
public import BinaryAdjacencyRank.UniformCommonTraceMoments
public import BinaryAdjacencyRank.UniformTraceCellLemma
public import BinaryAdjacencyRank.SourceMomentCompletionBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- One dyadic exponent and energy bound control all physical bank cells,
including every later protected registration, in the actual canonical graph.
The choices precede the additional trace, its value, and the bank. -/
theorem eventually_uniform_canonical_trace_moments (c₀ C₁ b κ ε : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∃ k : ℕ, ∃ E : ℝ, 0 ≤ E ∧ (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
      2*(2^k) ≤ scales.ell/2 ∧
      Real.sqrt r+(E+Real.log r)/(c₀/F) ≤ ε*(scales.ell:ℝ) ∧
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q),
    ∀ α : Module.Dual (ZMod 2) D,
      let raw := canonicalBankRaw G data.X data.a data.ha
      let T := traceCell raw (data.B i) D α
      ∃ v₀ ∈ T,
        |(Fintype.card D:ℝ)*T.card/(data.B i).card-1| ≤
          Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2) ∧
        affineSpan (ZMod 2) (raw '' (T:Set (Fin N)))=
          AffineSubspace.mk' (raw v₀) D.dualCoannihilator ∧
        (∀ L, (∀ h : D, L+h.val ∉ data.S) →
          |binaryFourier raw T L| ≤ Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)) ∧
        ∃ u : Fin N → D.dualCoannihilator,
          (∀ x ∈ T, (u x:canonicalBankDirection G data.X)=raw x-raw v₀) ∧
          (∀ L : Module.Dual (ZMod 2) D.dualCoannihilator, L ≠ 0 →
            |binaryFourier u T L| ≤ 1-(c₀/F)/4) ∧
          (∑ L : Module.Dual (ZMod 2) D.dualCoannihilator,
            |binaryFourier u T L|^(2*2^k)) ≤ Real.exp E := by
  obtain ⟨ZT,htrace⟩ := eventually_atTop.mp
    (eventually_uniform_traceCell_lemma c₀ C₁ hc₀ hc₀small hC₁)
  filter_upwards [eventually_source_uniform_conditioning_cost b hb,
    eventually_source_conditioning_dimension b hb,
    eventually_source_common_trace_moment_budget c₀ C₁ b 20 ε hc₀ (by linarith only [hc₀small])
      (by norm_num) hε hbτ,
    eventually_source_dyadic_moment_block_length,
    eventually_constant_power_margin ZT 0 (99/100) (by norm_num),eventually_ge_atTop (4:ℝ)]
    with r hcost hdim hcommon hlength hZT hr4
  intro N instN G F scales pattern data hrank
  let z : ℝ := Real.log N
  let q : ℝ := Fintype.card pattern.Q
  let n : ℝ := 200*(q+r*Real.log r/z+1)
  have hz : 0 < z := zero_lt_one.trans_le scales.z_ge_one
  have hrpos := scales.r_pos
  have hL : 0 ≤ Real.log r := zero_le_one.trans scales.log_r_ge_one
  have hFpos : 0 < F := zero_lt_one.trans_le scales.F_ge_one
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hcostAt := hcost q z F hq pattern.reserve_card_bound scales.z_lower scales.F_ge_one scales.F_log_r
  obtain ⟨k,E,hE,hklo,hkhi,hrow,hmoment⟩ := hcommon F (sourceDensity r z) z scales.ell n
    scales.F_ge_one scales.F_log_r scales.density_pos hz hn scales.group_lower hcostAt
    scales.group_floor_lower scales.density_order_upper scales.density_lower scales.quadratic_budget
  refine ⟨k,E,hE,hklo,hkhi,hlength scales.ell k scales.group_lower hklo,hrow,?_⟩
  intro D instD instW instDW hDdim hD i α
  have hDZ : (Module.finrank (ZMod 2) D:ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log z) :=
    hDdim.trans (hdim q z pattern.reserve_card_bound scales.z_lower scales.z_lower_power)
  have hzlarge : ZT ≤ z := by
    have hh : ZT ≤ Real.exp ((99/100:ℝ)*Real.log r) := by simpa only [zero_mul,Real.exp_zero,mul_one] using hZT
    exact hh.trans scales.z_lower_power
  have hθ : 0 ≤ sourceFourierScale c₀ C₁ z F := by
    dsimp only [sourceFourierScale]
    positivity
  have hSzero : 0 ∈ data.S := by
    rw [data.spectrum_eq]
    apply zero_mem_binarySpectrum _ _ data.X_nonempty _
    exact Real.exp_le_one_iff.mpr (by simpa only [sourceFourierScale] using neg_nonpos.mpr hθ)
  have hsmall (L : Module.Dual (ZMod 2) (canonicalBankDirection G data.X)) (hL : L ∉ data.S) :
      |binaryFourier (canonicalBankRaw G data.X data.a data.ha) data.X L| ≤
        Real.exp (-sourceFourierScale c₀ C₁ z F) := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hh
    apply hL
    rw [data.spectrum_eq]
    exact (mem_binarySpectrum _ _ _ _).mpr hh
  let P : ℝ := Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q)
  have hP : 1 ≤ P := by
    have hp : 0 < Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q) :=
      Fintype.card_pos_iff.mpr ⟨Sum.inl (Sum.inr ⟨0,Nat.mul_pos scales.g_pos scales.ell_pos⟩)⟩
    change (1:ℝ) ≤ (Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q):ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr hp)
  obtain ⟨v₀,hv₀,hsize,hspan,hambient,u,htranslate,hgap,hprimitive⟩ :=
    htrace z hzlarge F scales.F_ge_one scales.F_log_z
      (canonicalBankRaw G data.X data.a data.ha) data.X (data.B i) data.X_nonempty
      (data.bank_data i).1 (data.bank_subset i) P hP (data.bank_data i).2.2.1
      D hDZ data.S hD hSzero α (data.bank_data i).2.2.2 data.fourier_gap hsmall data.affine_mass
  refine ⟨v₀,hv₀,hsize,hspan,hambient,u,htranslate,hgap,?_⟩
  have hrole : P ≤ z^4 := by
    have hmain : ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) ≤ 3*r := by
      simpa only [Nat.add_comm] using scales.full_main_upper
    have hh := (source_physical_role_budget r z ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ)
      q b hr4 hb scales.z_lower hmain pattern.reserve_card_bound).1
    simpa only [P,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] using hh
  have hb₀ : (Module.finrank (ZMod 2) D:ℝ)+Real.log (4*P) ≤ n+2 := by
    have hh := source_common_trace_conditioning_cost r z P q
      ((Module.finrank (ZMod 2) D:ℝ)-q) scales.r_pos scales.log_r_ge_one hz
      scales.z_upper hP hrole hq (by linarith only [hDdim])
    dsimp only [n]
    linarith only [hh]
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hWdim : (Module.finrank (ZMod 2) D.dualCoannihilator:ℝ) ≤ z*F :=
    (Nat.cast_le.mpr (Submodule.finrank_le _)).trans
      ((Nat.cast_le.mpr data.dimension_bound).trans hrank)
  have hlogcard : Real.log (Fintype.card D.dualCoannihilator:ℝ) ≤ z*F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D.dualCoannihilator),ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    apply le_trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
    simpa only [mul_one] using hWdim
  exact hmoment ((Module.finrank (ZMod 2) D:ℝ)+Real.log (4*P))
    (Real.log (Fintype.card D.dualCoannihilator)) hb₀
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) hlogcard
    (fun _ : Unit => fun L => binaryFourier u _ L) (fun _ j => hprimitive j) ()
end BinaryAdjacencyRank
