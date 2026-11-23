module
public import BinaryAdjacencyRank.UniformCanonicalTraceMoments
public import BinaryAdjacencyRank.UniformPhysicalPacketAtoms
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Actual positional trace cells have exponentially small affine-row
atoms, with physical multiplicities and conditioning costs discharged. -/
theorem eventually_uniform_canonical_cell_atoms (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D)
      (L : Module.Dual (ZMod 2) (canonicalBankDirection G data.X)),
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      (∑ x : Fin N, if traceLinearForm G (canonicalBankDirection G data.X) x=L then
        (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤ Real.exp (-(1/2:ℝ)*Real.log N) := by
  obtain ⟨ZA,hatom⟩ := eventually_atTop.mp (eventually_uniform_trace_cell_atom_budget 4)
  filter_upwards [eventually_uniform_canonical_trace_moments c₀ C₁ b κ 1
      hc₀ hc₀small hC₁ hb hbτ (by norm_num),
    eventually_source_conditioning_dimension b hb,
    eventually_constant_power_margin ZA 0 (99/100) (by norm_num),
    eventually_constant_power_margin 2 0 (94/100) (by norm_num),eventually_ge_atTop (4:ℝ)]
    with r htrace hdim hZA hθtwo hr4
  intro N instN G F scales pattern data hrank hreg D instD instW instDW hDdim hD i α L
  classical
  let z := Real.log N
  let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
  let P : ℝ := Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q)
  have hmain : ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ) ≤ 3*r := by
    simpa only [Nat.add_comm] using scales.full_main_upper
  have hroles := source_physical_role_budget r z ((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ)
    (Fintype.card pattern.Q) b hr4 hb scales.z_lower hmain pattern.reserve_card_bound
  have hPup : P ≤ z^4 := by
    simpa only [P,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] using hroles.1
  have hPpos : 0 < P := by
    have hp : 0 < Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q) :=
      Fintype.card_pos_iff.mpr ⟨Sum.inl (Sum.inr ⟨0,Nat.mul_pos scales.g_pos scales.ell_pos⟩)⟩
    change (0:ℝ) < (Fintype.card ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q):ℝ)
    exact_mod_cast hp
  have hzlarge : ZA ≤ z := by
    have hh : ZA ≤ Real.exp ((99/100:ℝ)*Real.log r) := by simpa only [zero_mul,Real.exp_zero,mul_one] using hZA
    exact hh.trans scales.z_lower_power
  have hθ : 2 ≤ sourceFourierScale c₀ C₁ z F := by
    have hh : (2:ℝ) ≤ Real.exp ((94/100:ℝ)*Real.log r) := by simpa only [zero_mul,Real.exp_zero,mul_one] using hθtwo
    exact hh.trans scales.fourier_lower
  have hhalf : Real.exp (-sourceFourierScale c₀ C₁ z F/2) ≤ 1/2 := by
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at hh
      exact hh
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hθ,hlog2])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  obtain ⟨k,E,hE,hklo,hkhi,hblock,hrow,hall⟩ := htrace N G F scales pattern data hrank
  obtain ⟨v,hv,hsize,_⟩ := hall D hDdim hD i α
  have hBpos : 0 < ((data.B i).card:ℝ) := by exact_mod_cast (data.bank_data i).1.card_pos
  have hcellmass : (1/2:ℝ) ≤ (Fintype.card D:ℝ)*T.card/(data.B i).card := by
    have hh := (abs_le.mp hsize).1
    linarith only [hh,hhalf]
  have hcellsize : ((data.B i).card:ℝ)/2 ≤ (Fintype.card D:ℝ)*T.card := by
    have hh := (le_div_iff₀ hBpos).mp hcellmass
    linarith only [hh]
  have hXT : (data.X.card:ℝ) ≤ 4*P*(2:ℝ)^(Module.finrank (ZMod 2) D)*T.card := by
    have hbank := (data.bank_data i).2.2.1
    have hmult := mul_le_mul_of_nonneg_left hcellsize (show 0 ≤ 4*P by positivity)
    have hc : (Fintype.card D:ℝ)=(2:ℝ)^(Module.finrank (ZMod 2) D) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D),ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
    rw [hc] at hmult
    change (data.X.card:ℝ) ≤ 2*P*(data.B i).card at hbank
    nlinarith only [hbank,hmult]
  have hbudget := hatom z hzlarge data.X.card T.card P (reg G) (Module.finrank (ZMod 2) D)
    data.X_large hPpos hPup (Nat.cast_nonneg _) hreg (Nat.cast_nonneg _) hXT
    (hDdim.trans (hdim _ z pattern.reserve_card_bound scales.z_lower scales.z_lower_power))
  exact physical_trace_cell_atom_bound data.X T
    (fun x hx => data.bank_subset i ((mem_traceCell _ _ _ _ _).mp hx).1)
    (traceLinearForm G (canonicalBankDirection G data.X)) (reg G) z data.form_multiplicity hbudget L
end BinaryAdjacencyRank
